/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.BPQuasiCharacterDecomp
import GSpinGGP.TraceFormula.LieQCAddChar
import GSpinGGP.TraceFormula.JHatLieZeroExists
import GSpinGGP.TraceFormula.DescentNbhd

/-!
# Scaling decomposition of Lie quasi-characters on `𝔤⁰` (BP Prop 4.6.1(i))

This file proves the scaling decomposition of Lie quasi-characters on `𝔤⁰ = so(W) ⊕ so(V)`
(`GGPData.exists_decomp_lieZero`, discharging the hypothesis `hdecomp` of
`GGPData.S2_of_decomp_of_end` in `TraceFormula/LieStepAssembly.lean`) from Beuzart-Plessis's
Proposition 4.6.1(i) on the full Lie algebra `𝔤 = gspin(W) × gspin(V)` (`bp_prop_4_6_1_i`).

The two mathematical steps beyond the printed statement on `𝔤`:
1. **Passing between `𝔤 = 𝔷 ⊕ 𝔤⁰` and `𝔤⁰`.**
   * `lieRank_lie_eq`, `lieDelta_lie_eq_lieDelta_lieZero`: `rank 𝔤 = dim 𝔷 + rank 𝔤⁰`, hence
     `δ(𝔤) = δ(𝔤⁰)`.
   * `extLie`: extends `θ' : ↥d.lieZero → ℂ` to `θ̃(z + X₀) = 1_L(z) θ'(X₀)` on `𝔤`, where
     `L = closedBall (0 : F) 1 ×ˢ closedBall (0 : F) 1` is compact and open in `F × F`. This
     preserves `IsLieQuasiCharacter` (`isLieQuasiCharacter_extLie`), compact support modulo
     conjugation (`hasCompactSupportModConj_extLie`), and vanishing of regular nilpotent germs at
     `0` (`hasGermExpansionLie_extLie_zero`), using `jHat_eq_of_central` and
     `exists_isOrbitMeasure_isJHat_lieGrpCentralizer_lieZero`.
   * `restLie`: restricts `θ : ↥d.lie → ℂ` back to `z = 0` (`𝔤⁰`), commuting with `lieScale`
     (`restLie_lieScale`, `restLie_iterate_lieScale_sub`) and preserving `IsLieQuasiCharacter`,
     compact support modulo conjugation, and vanishing near `0`.
2. **Independence of `ψ`.** `bp_prop_4_6_1_i` is stated for one fixed `ψ` (as in BP §1.6); the
   output quasi-characters `θ₁, θ₂` on `𝔤⁰` are upgraded to `∀ ψ'` via
   `GGPData.isLieQuasiCharacter_lieZero_of_addChar` (`TraceFormula/LieQCAddChar.lean`).
-/

noncomputable section

open MeasureTheory Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-! ## 1. Rank, `δ(G)`, and nilpotent orbits on `𝔤 = 𝔷 ⊕ 𝔤⁰` -/

theorem finrank_lie_eq :
    Module.finrank F ↥d.lie = Module.finrank F ↥d.lieCenter + Module.finrank F ↥d.lieZero := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq d.lieCenter d.lie0
  rw [← d.lie_eq_center_sup_lie0, d.disjoint_lieCenter_lie0.eq_bot, finrank_bot, add_zero] at h
  exact h

theorem finrank_lieCentralizer_lie_eq (y : d.ambient) :
    Module.finrank F ↥(lieCentralizer d.lie y) =
      Module.finrank F ↥d.lieCenter + Module.finrank F ↥(lieCentralizer d.lieZero y) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq d.lieCenter
    (lieCentralizer d.lieZero y).toSubmodule
  rw [← d.lieCentralizer_lie_eq_lieCenter_sup y,
    (d.disjoint_lieCenter_lieCentralizer_lieZero y).eq_bot, finrank_bot, add_zero] at h
  exact h

/-- Projection `𝔤 → 𝔤⁰`, `X ↦ X − cenAlg (cenCoord X)`. -/
def projLieZero (X : ↥d.lie) : ↥d.lieZero :=
  ⟨(X : d.ambient) - d.cenAlg (d.cenCoord (X : d.ambient)),
    d.sub_cenAlg_cenCoord_mem_lie0 X.property⟩

@[simp] theorem coe_projLieZero (X : ↥d.lie) :
    ((d.projLieZero X : ↥d.lieZero) : d.ambient) =
      (X : d.ambient) - d.cenAlg (d.cenCoord (X : d.ambient)) := rfl

theorem continuous_projLieZero : Continuous d.projLieZero :=
  Continuous.subtype_mk
    (continuous_subtypeVal.sub (d.continuous_cenAlg.comp
      (d.continuous_cenCoord.comp continuous_subtypeVal))) _

theorem cenCoord_of_mem_lieZero {X : d.ambient} (hX : X ∈ d.lieZero) :
    d.cenCoord X = 0 := by
  have := d.cenCoord_cenAlg_add (w := (0 : F × F)) hX
  simpa [map_zero] using this

theorem projLieZero_incl (X : ↥d.lieZero) :
    d.projLieZero ⟨(X : d.ambient), d.lieZero_le_lie X.property⟩ = X := by
  apply Subtype.ext
  simp [coe_projLieZero, d.cenCoord_of_mem_lieZero X.property]

theorem lieCentralizer_sub_cenAlg (𝔤 : LieSubalgebra F d.ambient) (X : d.ambient) (w : F × F) :
    lieCentralizer 𝔤 (X - d.cenAlg w) = lieCentralizer 𝔤 X := by
  ext Y
  rw [mem_lieCentralizer, mem_lieCentralizer]
  refine and_congr_right fun _ => ?_
  rw [sub_mul, mul_sub, (d.cenAlg_commute w Y).eq]
  exact ⟨fun h => sub_left_inj.mp h, fun h => by rw [h]⟩

theorem lieGrpCentralizer_sub_cenAlg (X : d.ambient) (w : F × F) :
    lieGrpCentralizer d.G (X - d.cenAlg w) = lieGrpCentralizer d.G X := by
  ext u
  change u ∈ d.G ∧ (u : d.ambient) * (X - d.cenAlg w) = (X - d.cenAlg w) * (u : d.ambient) ↔
    u ∈ d.G ∧ (u : d.ambient) * X = X * (u : d.ambient)
  refine and_congr_right fun _ => ?_
  rw [mul_sub, sub_mul, (d.cenAlg_commute w (u : d.ambient)).eq]
  exact ⟨fun h => sub_left_inj.mp h, fun h => by rw [h]⟩

/-- **`rank 𝔤 = dim 𝔷 + rank 𝔤⁰`**. -/
theorem lieRank_lie_eq :
    lieRank d.lie = Module.finrank F ↥d.lieCenter + lieRank d.lieZero := by
  have hbdd0 : BddBelow (Set.range fun Y : ↥d.lieZero =>
      Module.finrank F ↥(lieCentralizer d.lieZero (Y : d.ambient))) :=
    ⟨0, fun _ _ => Nat.zero_le _⟩
  have hbdd : BddBelow (Set.range fun Y : ↥d.lie =>
      Module.finrank F ↥(lieCentralizer d.lie (Y : d.ambient))) :=
    ⟨0, fun _ _ => Nat.zero_le _⟩
  have hle1 : Module.finrank F ↥d.lieCenter + lieRank d.lieZero ≤ lieRank d.lie := by
    unfold lieRank
    refine le_ciInf fun X => ?_
    rw [← d.lieCentralizer_sub_cenAlg d.lie (X : d.ambient) (d.cenCoord (X : d.ambient)),
      d.finrank_lieCentralizer_lie_eq]
    exact Nat.add_le_add_left (ciInf_le hbdd0 (d.projLieZero X)) _
  have hle2 : lieRank d.lie ≤ Module.finrank F ↥d.lieCenter + lieRank d.lieZero := by
    obtain ⟨X₀, hX₀⟩ := Nat.sInf_mem (Set.range_nonempty fun Y : ↥d.lieZero =>
      Module.finrank F ↥(lieCentralizer d.lieZero (Y : d.ambient)))
    have hr : lieRank d.lieZero = Module.finrank F ↥(lieCentralizer d.lieZero (X₀ : d.ambient)) :=
      hX₀.symm
    rw [hr, ← d.finrank_lieCentralizer_lie_eq (X₀ : d.ambient)]
    exact ciInf_le hbdd ⟨(X₀ : d.ambient), d.lieZero_le_lie X₀.property⟩
  exact le_antisymm hle2 hle1

/-- **`δ(𝔤) = δ(𝔤⁰)`**: subtracting the central summand `𝔷` leaves `dim − rank` unchanged. -/
theorem lieDelta_lie_eq_lieDelta_lieZero :
    lieDelta d.lie = lieDelta d.lieZero := by
  unfold lieDelta
  rw [d.finrank_lie_eq, d.lieRank_lie_eq]
  omega

/-- An element of `𝔤` is regular semisimple in `𝔤` iff its `𝔤⁰`-projection is regular semisimple
in `𝔤⁰`. -/
theorem isRegularSS_lie_iff_projLieZero (X : ↥d.lie) :
    IsRegularSS d.lie (X : d.ambient) ↔
      IsRegularSS d.lieZero ((d.projLieZero X : ↥d.lieZero) : d.ambient) := by
  have hdecomp : (X : d.ambient) =
      d.cenAlg (d.cenCoord (X : d.ambient)) + (d.projLieZero X : d.ambient) := by
    simp [coe_projLieZero]
  have hZ : d.cenAlg (d.cenCoord (X : d.ambient)) ∈ d.lieCenter := d.cenAlg_mem_lieCenter _
  have hZss : IsSS F (d.cenAlg (d.cenCoord (X : d.ambient))) := d.isSS_of_mem_lieCenter hZ
  have hZnss : IsSS F (-(d.cenAlg (d.cenCoord (X : d.ambient)))) :=
    d.isSS_of_mem_lieCenter (d.lieCenter.neg_mem hZ)
  have hcent : lieCentralizer d.lieZero (X : d.ambient) =
      lieCentralizer d.lieZero (d.projLieZero X : d.ambient) :=
    (d.lieCentralizer_sub_cenAlg d.lieZero (X : d.ambient) _).symm
  rw [← d.isRegularSS_lieZero_iff]
  unfold IsRegularSS
  rw [hcent]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · rw [coe_projLieZero, sub_eq_add_neg]
    exact isSS_add_of_commute (d.cenAlg_commute _ _).neg_left.symm h hZnss
  · rw [hdecomp]
    exact isSS_add_of_commute (d.cenAlg_commute _ _) hZss h

/-- **Transport of nilpotent orbits and `ĵ` between `𝔤⁰_D` and `𝔤_D = 𝔷 ⊕ 𝔤⁰_D`** at any
semisimple `D ∈ 𝔤⁰(F)`. -/
theorem exists_nilOrbitEquiv_lieZero_lie (ψ : NontrivialAddChar F) {D : d.ambient}
    (hD : D ∈ d.lieZero) (hDss : IsSS F D) :
    ∃ E : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D) ≃
        NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lie D),
      (∀ O', (Subtype.val '' nilOrbitSet (E O') : Set d.ambient) =
        Subtype.val '' nilOrbitSet O') ∧
      ∀ (O' : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D))
        (Z Y₀ : d.ambient), Z ∈ d.lieCenter → Y₀ ∈ lieCentralizer d.lieZero D →
        IsRegularSS (lieCentralizer d.lie D) (Z + Y₀) →
        jHat (lieGrpCentralizer d.G D) (lieCentralizer d.lie D) d.bilin ψ (E O') (Z + Y₀) =
          jHat (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D) d.bilin ψ O' Y₀ := by
  obtain ⟨g, hgss, hcomm⟩ := d.exists_commute_iff (d.lieZero_le_lie hD) hDss
  have hG : grpCentralizer d.G (g : d.ambientˣ) = lieGrpCentralizer d.G D :=
    grpCentralizer_eq_lieGrpCentralizer hcomm
  have h𝔤 : lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient) = lieCentralizer d.lie D :=
    lieCentralizer_eq_of_commute_iff hcomm
  have hsum := d.lieCentralizer_lie_eq_lieCenter_sup D
  have hdisj := d.disjoint_lieCenter_lieCentralizer_lieZero D
  have hcen : ∀ Z ∈ d.lieCenter, ∀ a : d.ambient, Commute Z a :=
    fun Z hZ a => d.commute_of_mem_lieCenter hZ a
  have horth : ∀ Z ∈ d.lieCenter, ∀ Y ∈ lieCentralizer d.lieZero D, d.bilin Z Y = 0 :=
    fun Z hZ Y hY => by
      rw [GGPData.bilin_apply, d.commute_of_mem_lieCenter hZ Y, ← GGPData.bilin_apply]
      exact d.bilin_lieCentralizer_lieZero_lieCenter hY hZ
  have hnd𝔥 : (restrictForm (lieCentralizer d.lie D) d.bilin).Nondegenerate := by
    rw [← h𝔤]; exact restrictForm_lieCentralizer_nondegenerate d g hgss
  have hnd𝔪 := d.restrictForm_lieCentralizer_lieZero_nondegenerate hD hDss
  have hopen𝔥 : IsOpen {Y : ↥(lieCentralizer d.lie D) |
      IsRegularSS (lieCentralizer d.lie D) (Y : d.ambient)} := by
    rw [← h𝔤]; exact isOpen_setOf_isRegularSS_lieCentralizer d g hgss
  have hG𝔪 : ∀ u ∈ lieGrpCentralizer d.G D, ∀ Y ∈ lieCentralizer d.lieZero D,
      (u : d.ambient) * Y * (↑u⁻¹ : d.ambient) ∈ lieCentralizer d.lieZero D :=
    conj_mem_lieCentralizer_of_mem_lieGrpCentralizer
      (fun u hu Y hY => d.conj_mem_lie0 ⟨u, hu⟩ hY) D
  have huniq : ∀ (O : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lie D))
      (μ ν : Measure ↥(lieCentralizer d.lie D)),
      IsOrbitMeasure (lieGrpCentralizer d.G D) (lieCentralizer d.lie D) d.bilin ψ O μ →
      IsOrbitMeasure (lieGrpCentralizer d.G D) (lieCentralizer d.lie D) d.bilin ψ O ν →
      μ = ν := by
    have key : ∀ (G' : Subgroup d.ambientˣ) (𝔤' : LieSubalgebra F d.ambient),
        G' = grpCentralizer d.G (g : d.ambientˣ) →
        𝔤' = lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient) →
        ∀ (O : NilOrbit G' 𝔤') (μ ν : Measure ↥𝔤'), IsOrbitMeasure G' 𝔤' d.bilin ψ O μ →
          IsOrbitMeasure G' 𝔤' d.bilin ψ O ν → μ = ν := by
      rintro G' 𝔤' rfl rfl
      exact isOrbitMeasure_unique d ψ g hgss
    exact key _ _ hG.symm h𝔤.symm
  have hle : lieCentralizer d.lieZero D ≤ lieCentralizer d.lie D :=
    fun W hW => mem_of_toSubmodule_eq_sup_right hsum hW
  have hnil : ∀ N ∈ lieCentralizer d.lie D, IsNilpotent N → N ∈ lieCentralizer d.lieZero D :=
    fun N hN hn => by
      obtain ⟨hNl, hND⟩ := mem_lieCentralizer.mp hN
      exact mem_lieCentralizer.mpr ⟨d.mem_lie0_of_isNilpotent hNl hn, hND⟩
  obtain ⟨E, hE⟩ := exists_nilOrbitEquiv_of_le (G := lieGrpCentralizer d.G D) hle hnil
  refine ⟨E, hE, fun O' Z Y₀ hZ hY₀ hreg => ?_⟩
  have hex := d.exists_isOrbitMeasure_isJHat_lieGrpCentralizer_lieZero ψ hD hDss O'
  exact jHat_eq_of_central ψ hsum hdisj hcen (fun Z hZ => d.isSS_of_mem_lieCenter hZ)
    horth hnd𝔥 hnd𝔪 hG𝔪 huniq hopen𝔥 (hE O') hex.1 hex.2 hZ hY₀ hreg

/-- At `0`, the orbit equivalence `E : Nil(𝔤⁰) ≃ Nil(𝔤)` matches regular nilpotent orbits. -/
theorem mem_nilReg_lie_iff_of_eq_set
    {O : NilOrbit (lieGrpCentralizer d.G 0) (lieCentralizer d.lie 0)}
    {O' : NilOrbit (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0)}
    (hset : (Subtype.val '' nilOrbitSet O : Set d.ambient) = Subtype.val '' nilOrbitSet O') :
    O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lie 0) ↔
      O' ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0) := by
  have hG0 : ∀ g ∈ lieGrpCentralizer d.G 0, ∀ Y ∈ lieCentralizer d.lieZero 0,
      (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈ lieCentralizer d.lieZero 0 :=
    conj_mem_lieCentralizer_of_mem_lieGrpCentralizer
      (fun g hg Y hY => d.conj_mem_lie0 ⟨g, hg⟩ hY) 0
  have hGl : ∀ g ∈ lieGrpCentralizer d.G 0, ∀ Y ∈ lieCentralizer d.lie 0,
      (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈ lieCentralizer d.lie 0 :=
    conj_mem_lieCentralizer_of_mem_lieGrpCentralizer d.conj_mem_lie_of_mem 0
  set X' := Quotient.out O'
  have hX'mem : (⟨X'.val, X'.property.1⟩ : ↥(lieCentralizer d.lieZero 0)) ∈ nilOrbitSet O' :=
    out_mem_nilOrbitSet O'
  have hXmem : X'.val ∈ (Subtype.val '' nilOrbitSet O : Set d.ambient) := by
    rw [hset]; exact ⟨⟨X'.val, X'.property.1⟩, hX'mem, rfl⟩
  obtain ⟨Y, hY, hYX'⟩ := hXmem
  have hOeq : O = Quotient.mk (nilSetoid _ _) ⟨Y.val, Y.property, hY.1⟩ := hY.2.symm
  have hO'eq : O' = Quotient.mk (nilSetoid _ _) X' := (Quotient.out_eq O').symm
  have h1 := mk_mem_nilReg_iff hGl ⟨Y.val, Y.property, hY.1⟩
  have h2 := mk_mem_nilReg_iff hG0 X'
  rw [hOeq, hO'eq]
  refine h1.trans (Iff.trans ?_ h2.symm)
  set x : d.ambient := X'.val
  have hx0 : x ∈ d.lieZero := lieCentralizer_zero d.lieZero ▸ X'.property.1
  change IsRegularNil (lieCentralizer d.lie 0) Y.val ↔ IsRegularNil (lieCentralizer d.lieZero 0) x
  rw [hYX', lieCentralizer_zero, lieCentralizer_zero]
  unfold IsRegularNil
  rw [d.finrank_lieCentralizer_lie_eq x, d.lieRank_lie_eq]
  exact ⟨fun h => ⟨hx0, h.2.1, by omega⟩, fun h => ⟨d.lieZero_le_lie h.1, h.2.1, by omega⟩⟩

/-! ## 2. Extension `𝔤⁰ → 𝔤` (with compact open cutoff on `𝔷`) and restriction `𝔤 → 𝔤⁰` -/

/-- The compact open unit box `closedBall (0 : F) 1 ×ˢ closedBall (0 : F) 1 ⊆ F × F` used to cut
off the central coordinate `𝔷 ≅ F × F`. -/
def cenBox : Set (F × F) :=
  Metric.closedBall (0 : F) 1 ×ˢ Metric.closedBall (0 : F) 1

theorem zero_mem_cenBox : (0 : F × F) ∈ cenBox (F := F) :=
  ⟨Metric.mem_closedBall_self zero_le_one, Metric.mem_closedBall_self zero_le_one⟩

theorem isOpen_cenBox : IsOpen (cenBox (F := F)) :=
  (IsUltrametricDist.isOpen_closedBall (0 : F) one_ne_zero).prod
    (IsUltrametricDist.isOpen_closedBall (0 : F) one_ne_zero)

theorem isClosed_cenBox : IsClosed (cenBox (F := F)) :=
  Metric.isClosed_closedBall.prod Metric.isClosed_closedBall

theorem isCompact_cenBox : IsCompact (cenBox (F := F)) := by
  haveI : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  exact (isCompact_closedBall (0 : F) 1).prod (isCompact_closedBall (0 : F) 1)

open Classical in
/-- Extension of `θ' : 𝔤⁰ → ℂ` to `𝔤 = 𝔷 ⊕ 𝔤⁰` by cutting off the central coordinate with
`cenBox`: `θ̃(z + X₀) = 1_{cenBox}(z) θ'(X₀)`. -/
def extLie (θ' : ↥d.lieZero → ℂ) (X : ↥d.lie) : ℂ :=
  if d.cenCoord (X : d.ambient) ∈ cenBox (F := F) then
    θ' (d.projLieZero X)
  else 0

/-- Restriction of `θ : 𝔤 → ℂ` to `𝔤⁰` (`z = 0`). -/
def restLie (θ : ↥d.lie → ℂ) (X : ↥d.lieZero) : ℂ :=
  θ ⟨(X : d.ambient), d.lieZero_le_lie X.property⟩

@[simp] theorem restLie_extLie (θ' : ↥d.lieZero → ℂ) : d.restLie (d.extLie θ') = θ' := by
  funext X
  simp only [restLie, extLie, d.cenCoord_of_mem_lieZero X.property, zero_mem_cenBox, ↓reduceIte,
    d.projLieZero_incl]

theorem restLie_lieScale (c : F) (θ : ↥d.lie → ℂ) :
    d.restLie (GSpinGGP.lieScale c θ) = GSpinGGP.lieScale c (d.restLie θ) := by
  funext X
  simp only [restLie, lieScale_apply, lieDelta_lie_eq_lieDelta_lieZero]
  rfl

theorem restLie_iterate_lieScale_sub (c : F) (k : ℕ) (θ : ↥d.lie → ℂ) :
    d.restLie ((fun φ => GSpinGGP.lieScale c φ - φ)^[k] θ) =
      (fun φ => GSpinGGP.lieScale c φ - φ)^[k] (d.restLie θ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    funext X
    change d.restLie (GSpinGGP.lieScale c _) X - d.restLie _ X = _
    rw [d.restLie_lieScale]
    rfl

/-- **`extLie` preserves `IsLieQuasiCharacter`**. -/
theorem isLieQuasiCharacter_extLie (ψ : NontrivialAddChar F) {θ' : ↥d.lieZero → ℂ}
    (hθ' : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ') :
    IsLieQuasiCharacter d.G d.lie d.bilin ψ (d.extLie θ') := by
  classical
  refine ⟨fun g hg Y Z hY hZ => ?_, fun X hXss => ?_⟩
  · set g' : ↥d.G := ⟨g, hg⟩
    have hcen : d.cenCoord (Z : d.ambient) = d.cenCoord (Y : d.ambient) := by
      rw [hZ]; exact d.cenCoord_conj g' (Y : d.ambient)
    unfold extLie
    rw [hcen]
    split_ifs with hmem
    · refine hθ'.1 g hg (d.projLieZero Y) (d.projLieZero Z)
        ⟨(d.projLieZero Y).property, (d.isRegularSS_lie_iff_projLieZero Y).mp hY.2⟩ ?_
      rw [coe_projLieZero, coe_projLieZero, hcen, hZ, mul_sub, sub_mul]
      have hcz : (g : d.ambient) * d.cenAlg (d.cenCoord (Y : d.ambient)) *
          ((g⁻¹ : d.ambientˣ) : d.ambient) = d.cenAlg (d.cenCoord (Y : d.ambient)) := by
        rw [← (d.cenAlg_commute _ _).eq, mul_assoc]; simp
      rw [hcz]
    · rfl
  · by_cases hXL : d.cenCoord (X : d.ambient) ∈ cenBox (F := F)
    · -- `X` lies in `cenCoord ⁻¹' cenBox`, where `extLie θ'` agrees with `θ' ∘ projLieZero`.
      set X₀ : ↥d.lieZero := d.projLieZero X
      have hZ : d.cenAlg (d.cenCoord (X : d.ambient)) ∈ d.lieCenter := d.cenAlg_mem_lieCenter _
      have hX₀ss : IsSS F (X₀ : d.ambient) := by
        rw [coe_projLieZero, sub_eq_add_neg]
        exact isSS_add_of_commute (d.cenAlg_commute _ _).neg_left.symm hXss
          (d.isSS_of_mem_lieCenter (d.lieCenter.neg_mem hZ))
      obtain ⟨e₀, hfin₀, ω₀, hω₀, hexp₀⟩ := hθ'.2 X₀ hX₀ss
      obtain ⟨E, -, hEj⟩ := d.exists_nilOrbitEquiv_lieZero_lie ψ X₀.property hX₀ss
      have hGeq : lieGrpCentralizer d.G (X : d.ambient) = lieGrpCentralizer d.G (X₀ : d.ambient) :=
        (d.lieGrpCentralizer_sub_cenAlg (X : d.ambient) _).symm
      have h𝔤eq : lieCentralizer d.lie (X : d.ambient) = lieCentralizer d.lie (X₀ : d.ambient) :=
        (d.lieCentralizer_sub_cenAlg d.lie (X : d.ambient) _).symm
      let C := nilOrbitCongr hGeq h𝔤eq
      let Φ := C.trans E.symm
      have hcont1 : Continuous fun Y : d.ambient => d.cenCoord ((X : d.ambient) + Y) :=
        d.continuous_cenCoord.comp (continuous_const.add continuous_id)
      have hω1 : (fun Y : d.ambient => d.cenCoord ((X : d.ambient) + Y)) ⁻¹' cenBox ∈
          𝓝 (0 : d.ambient) :=
        hcont1.continuousAt.preimage_mem_nhds (by simpa using (isOpen_cenBox (F := F)).mem_nhds hXL)
      have hcont2 : Continuous fun Y : d.ambient => Y - d.cenAlg (d.cenCoord Y) :=
        continuous_id.sub (d.continuous_cenAlg.comp d.continuous_cenCoord)
      have hω2 : (fun Y : d.ambient => Y - d.cenAlg (d.cenCoord Y)) ⁻¹' ω₀ ∈ 𝓝 (0 : d.ambient) :=
        hcont2.continuousAt.preimage_mem_nhds (by simpa [d.cenCoord_zero, map_zero] using hω₀)
      refine ⟨e₀ ∘ Φ, (hfin₀.preimage Φ.injective.injOn).subset fun _ h => h, _, inter_mem hω1 hω2,
        fun Y hY hYc hYr Z hZeq => ?_⟩
      have hZL : d.cenCoord (Z : d.ambient) ∈ cenBox (F := F) := by rw [hZeq]; exact hY.1
      have hYc₀ : Y ∈ lieCentralizer d.lie (X₀ : d.ambient) := h𝔤eq ▸ hYc
      have hYr₀ : IsRegularSS (lieCentralizer d.lie (X₀ : d.ambient)) Y := h𝔤eq ▸ hYr
      set ZY : d.ambient := d.cenAlg (d.cenCoord Y)
      set Y₀ : d.ambient := Y - ZY
      have hZYc : ZY ∈ d.lieCenter := d.cenAlg_mem_lieCenter _
      have hY₀mem : Y₀ ∈ lieCentralizer d.lieZero (X₀ : d.ambient) := by
        obtain ⟨hYl, hYX₀⟩ := mem_lieCentralizer.mp hYc₀
        refine mem_lieCentralizer.mpr ⟨d.sub_cenAlg_cenCoord_mem_lie0 hYl, ?_⟩
        rw [mul_sub, sub_mul, hYX₀, (d.cenAlg_commute _ _).eq]
      have hZYadd : ZY + Y₀ = Y := add_sub_cancel ZY Y
      have hY₀reg : IsRegularSS (lieCentralizer d.lieZero (X₀ : d.ambient)) Y₀ := by
        have hY₀ss : IsSS F Y₀ := by
          rw [show Y₀ = Y + (-ZY) from sub_eq_add_neg Y ZY]
          exact isSS_add_of_commute (d.cenAlg_commute _ _).neg_left.symm hYr₀.1
            (d.isSS_of_mem_lieCenter (d.lieCenter.neg_mem hZYc))
        have hsum := d.lieCentralizer_lie_eq_lieCenter_sup (X₀ : d.ambient)
        have hle : lieCentralizer d.lieZero (X₀ : d.ambient) ≤
            lieCentralizer d.lie (X₀ : d.ambient) :=
          fun W hW => mem_of_toSubmodule_eq_sup_right hsum hW
        have hle' : lieCentralizer (lieCentralizer d.lieZero (X₀ : d.ambient)) Y₀ ≤
            lieCentralizer (lieCentralizer d.lie (X₀ : d.ambient)) Y := fun W hW => by
          obtain ⟨hW0, hWY₀⟩ := mem_lieCentralizer.mp hW
          refine mem_lieCentralizer.mpr ⟨hle hW0, ?_⟩
          rw [← hZYadd, add_mul, mul_add, hWY₀, (d.cenAlg_commute _ W).eq]
        exact ⟨hY₀ss, isLieAbelian_of_le hle' hYr₀.2⟩
      have hprojZ : ((d.projLieZero Z : ↥d.lieZero) : d.ambient) = (X₀ : d.ambient) + Y₀ := by
        have hadd : d.cenCoord ((X : d.ambient) + Y) =
            d.cenCoord (X : d.ambient) + d.cenCoord Y := by
          unfold cenCoord; rw [d.trPair_add, mul_add]
        simp only [coe_projLieZero, hZeq, hadd, map_add, X₀, Y₀, ZY]
        abel
      unfold extLie
      rw [ite_eq_left hZL, hexp₀ Y₀ hY.2 hY₀mem hY₀reg (d.projLieZero Z) hprojZ,
        ← finsum_comp_equiv Φ.symm]
      refine finsum_congr fun O' => ?_
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      congr 1
      have hΦsymm : Φ.symm O' = C.symm (E O') := rfl
      rw [hΦsymm, show jHat (lieGrpCentralizer d.G (X : d.ambient))
          (lieCentralizer d.lie (X : d.ambient)) d.bilin ψ (C.symm (E O')) Y =
          jHat (lieGrpCentralizer d.G (X₀ : d.ambient))
          (lieCentralizer d.lie (X₀ : d.ambient)) d.bilin ψ (E O') Y from by
            rw [← jHat_nilOrbitCongr hGeq h𝔤eq d.bilin ψ (C.symm (E O')) Y]
            simp [C]]
      rw [← hZYadd]
      exact (hEj O' ZY Y₀ hZYc hY₀mem (hZYadd.symm ▸ hYr₀)).symm
    · -- `X ∉ cenCoord ⁻¹' cenBox`: `extLie θ'` vanishes near `X`.
      have hcont : Continuous fun Y : d.ambient => d.cenCoord ((X : d.ambient) + Y) :=
        d.continuous_cenCoord.comp (continuous_const.add continuous_id)
      refine ⟨0, by simp, _,
        hcont.continuousAt.preimage_mem_nhds
          (by simpa using (isClosed_cenBox (F := F)).isOpen_compl.mem_nhds hXL),
        fun Y hY _ _ Z hZ => ?_⟩
      have hZnot : d.cenCoord (Z : d.ambient) ∉ cenBox (F := F) := by rw [hZ]; exact hY
      simp [extLie, hZnot]

/-- **`extLie` preserves compact support modulo conjugation**. -/
theorem hasCompactSupportModConj_extLie {θ' : ↥d.lieZero → ℂ}
    (hsupp : d.HasCompactSupportModConjLie θ') :
    HasCompactSupportModConj d.G d.lie (d.extLie θ') := by
  obtain ⟨C₀, hC₀, hC₀s⟩ := hsupp
  let f : (F × F) × ↥d.lieZero → ↥d.lie := fun p =>
    ⟨d.cenAlg p.1 + (p.2 : d.ambient),
      d.lie.add_mem (d.cenAlg_mem_lie p.1) (d.lieZero_le_lie p.2.property)⟩
  have hfcont : Continuous f :=
    Continuous.subtype_mk
      ((d.continuous_cenAlg.comp _root_.continuous_fst).add
        (continuous_subtypeVal.comp _root_.continuous_snd)) _
  refine ⟨f '' (cenBox (F := F) ×ˢ C₀), ((isCompact_cenBox (F := F)).prod hC₀).image hfcont,
    fun X hXr hX0 => ?_⟩
  have hXL : d.cenCoord (X : d.ambient) ∈ cenBox (F := F) := by
    by_contra hnot
    exact hX0 (by simp [extLie, hnot])
  have hθ'0 : θ' (d.projLieZero X) ≠ 0 := by
    simpa [extLie, hXL] using hX0
  obtain ⟨g, Y, hYC₀, hXY⟩ := hC₀s (d.projLieZero X)
    ((d.isRegularSS_lie_iff_projLieZero X).mp hXr) hθ'0
  refine ⟨(g : d.ambientˣ), g.property, f (d.cenCoord (X : d.ambient), Y),
    ⟨(d.cenCoord (X : d.ambient), Y), ⟨hXL, hYC₀⟩, rfl⟩, ?_⟩
  change (X : d.ambient) = ((g : d.ambientˣ) : d.ambient) *
    (d.cenAlg (d.cenCoord (X : d.ambient)) + (Y : d.ambient)) *
    ((g⁻¹ : d.ambientˣ) : d.ambient)
  rw [d.conj_add_cenAlg]
  have hXY' : (d.projLieZero X : d.ambient) =
      ((g : d.ambientˣ) : d.ambient) * (Y : d.ambient) * ((g⁻¹ : d.ambientˣ) : d.ambient) :=
    congrArg Subtype.val hXY
  rw [← hXY', coe_projLieZero, add_sub_cancel]

/-- **Transport of a local expansion at `0` from `𝔤⁰` to `𝔤`**, preserving vanishing on
`Nil_reg`. -/
theorem hasGermExpansionLie_extLie_zero (ψ : NontrivialAddChar F) {θ' : ↥d.lieZero → ℂ}
    {e₀ : NilOrbit (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0) → ℂ}
    (he₀ : HasGermExpansionLie d.G d.lieZero d.bilin ψ θ' 0 e₀)
    (h0 : ∀ O' ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0), e₀ O' = 0) :
    ∃ e : NilOrbit (lieGrpCentralizer d.G 0) (lieCentralizer d.lie 0) → ℂ,
      HasGermExpansionLie d.G d.lie d.bilin ψ (d.extLie θ') 0 e ∧
        ∀ O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lie 0), e O = 0 := by
  obtain ⟨E, hEset, hEj⟩ :=
    d.exists_nilOrbitEquiv_lieZero_lie ψ d.lieZero.zero_mem (isSS_zero F)
  obtain ⟨hfin₀, ω₀, hω₀, hexp₀⟩ := he₀
  have h0L : d.cenCoord (0 : d.ambient) ∈ cenBox (F := F) := by
    rw [d.cenCoord_zero]; exact zero_mem_cenBox
  have hω1 : d.cenCoord ⁻¹' cenBox ∈ 𝓝 (0 : d.ambient) :=
    d.continuous_cenCoord.continuousAt.preimage_mem_nhds
      ((isOpen_cenBox (F := F)).mem_nhds h0L)
  have hcont2 : Continuous fun Y : d.ambient => Y - d.cenAlg (d.cenCoord Y) :=
    continuous_id.sub (d.continuous_cenAlg.comp d.continuous_cenCoord)
  have hω2 : (fun Y : d.ambient => Y - d.cenAlg (d.cenCoord Y)) ⁻¹' ω₀ ∈ 𝓝 (0 : d.ambient) :=
    hcont2.continuousAt.preimage_mem_nhds
      (by simpa [d.cenCoord_zero, map_zero] using hω₀)
  refine ⟨e₀ ∘ E.symm, ⟨(hfin₀.preimage E.symm.injective.injOn).subset fun _ h => h,
    _, inter_mem hω1 hω2, fun Y hY hYc hYr Z hZeq => ?_⟩, fun O hO => ?_⟩
  · have hZY : (Z : d.ambient) = Y := by simpa using hZeq
    have hZL : d.cenCoord (Z : d.ambient) ∈ cenBox (F := F) := by rw [hZY]; exact hY.1
    set ZY : d.ambient := d.cenAlg (d.cenCoord Y)
    set Y₀ : d.ambient := Y - ZY
    have hZYc : ZY ∈ d.lieCenter := d.cenAlg_mem_lieCenter _
    have hY₀mem : Y₀ ∈ lieCentralizer d.lieZero 0 := by
      rw [lieCentralizer_zero] at hYc ⊢
      exact d.sub_cenAlg_cenCoord_mem_lie0 hYc
    have hZYadd : ZY + Y₀ = Y := add_sub_cancel ZY Y
    have hY₀reg : IsRegularSS (lieCentralizer d.lieZero 0) Y₀ := by
      rw [lieCentralizer_zero] at hYr ⊢
      exact (d.isRegularSS_lie_iff_projLieZero Z).mp (hZY.symm ▸ hYr) |> fun h => by
        simpa [coe_projLieZero, hZY, Y₀, ZY] using h
    have hprojZ : ((d.projLieZero Z : ↥d.lieZero) : d.ambient) = 0 + Y₀ := by
      simp [coe_projLieZero, hZY, Y₀, ZY]
    unfold extLie
    rw [ite_eq_left hZL, hexp₀ Y₀ hY.2 hY₀mem hY₀reg (d.projLieZero Z) hprojZ,
      ← finsum_comp_equiv E]
    refine finsum_congr fun O' => ?_
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    congr 1
    rw [← hZYadd]
    exact (hEj O' ZY Y₀ hZYc hY₀mem (hZYadd.symm ▸ hYr)).symm
  · have hO' : E.symm O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0) :=
      (d.mem_nilReg_lie_iff_of_eq_set (by simpa using hEset (E.symm O))).mp hO
    exact h0 (E.symm O) hO'

/-- **`restLie` preserves `IsLieQuasiCharacter`**. -/
theorem isLieQuasiCharacter_restLie (ψ : NontrivialAddChar F) {θ : ↥d.lie → ℂ}
    (hθ : IsLieQuasiCharacter d.G d.lie d.bilin ψ θ) :
    IsLieQuasiCharacter d.G d.lieZero d.bilin ψ (d.restLie θ) := by
  refine ⟨fun g hg Y Z hY hZ => ?_, fun X hXss => ?_⟩
  · exact hθ.1 g hg ⟨Y, d.lieZero_le_lie Y.property⟩ ⟨Z, d.lieZero_le_lie Z.property⟩
      ⟨d.lieZero_le_lie hY.1, d.isRegularSS_lieZero_iff.mp hY.2⟩ hZ
  · obtain ⟨e, hfin, ω, hω, hexp⟩ := hθ.2 ⟨X, d.lieZero_le_lie X.property⟩ hXss
    obtain ⟨E, -, hEj⟩ := d.exists_nilOrbitEquiv_lieZero_lie ψ X.property hXss
    refine ⟨e ∘ E, (hfin.preimage E.injective.injOn).subset fun _ h => h, ω, hω,
      fun Y hYω hYc hYr Z hZeq => ?_⟩
    have hsum := d.lieCentralizer_lie_eq_lieCenter_sup (X : d.ambient)
    have hle : lieCentralizer d.lieZero (X : d.ambient) ≤ lieCentralizer d.lie (X : d.ambient) :=
      fun W hW => mem_of_toSubmodule_eq_sup_right hsum hW
    have hYcl : Y ∈ lieCentralizer d.lie (X : d.ambient) := hle hYc
    have hYrl : IsRegularSS (lieCentralizer d.lie (X : d.ambient)) Y := by
      refine ⟨hYr.1, isLieAbelian_iff_forall_commute.mpr fun W₁ hW₁ W₂ hW₂ => ?_⟩
      obtain ⟨hW₁l, hW₁Y⟩ := mem_lieCentralizer.mp hW₁
      obtain ⟨hW₂l, hW₂Y⟩ := mem_lieCentralizer.mp hW₂
      have h1 : W₁ ∈ d.lieCenter ⊔ (lieCentralizer d.lieZero (X : d.ambient)).toSubmodule := by
        rw [← hsum]; exact hW₁l
      have h2 : W₂ ∈ d.lieCenter ⊔ (lieCentralizer d.lieZero (X : d.ambient)).toSubmodule := by
        rw [← hsum]; exact hW₂l
      obtain ⟨z₁, hz₁, w₁, hw₁, rfl⟩ := Submodule.mem_sup.mp h1
      obtain ⟨z₂, hz₂, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp h2
      have hw₁Y : w₁ ∈ lieCentralizer (lieCentralizer d.lieZero (X : d.ambient)) Y := by
        refine mem_lieCentralizer.mpr ⟨hw₁, ?_⟩
        rw [mul_add, add_mul, d.commute_of_mem_lieCenter hz₁ Y] at hW₁Y
        exact add_left_cancel hW₁Y
      have hw₂Y : w₂ ∈ lieCentralizer (lieCentralizer d.lieZero (X : d.ambient)) Y := by
        refine mem_lieCentralizer.mpr ⟨hw₂, ?_⟩
        rw [mul_add, add_mul, d.commute_of_mem_lieCenter hz₂ Y] at hW₂Y
        exact add_left_cancel hW₂Y
      have hcommw : w₁ * w₂ = w₂ * w₁ :=
        isLieAbelian_iff_forall_commute.mp hYr.2 w₁ hw₁Y w₂ hw₂Y
      calc (z₁ + w₁) * (z₂ + w₂)
          = z₁ * z₂ + z₁ * w₂ + w₁ * z₂ + w₁ * w₂ := by
            rw [add_mul, mul_add, mul_add]; abel
        _ = z₂ * z₁ + w₂ * z₁ + z₂ * w₁ + w₂ * w₁ := by
            rw [d.commute_of_mem_lieCenter hz₁ z₂, d.commute_of_mem_lieCenter hz₁ w₂,
              ← d.commute_of_mem_lieCenter hz₂ w₁, hcommw]
        _ = (z₂ + w₂) * (z₁ + w₁) := by
            rw [add_mul, mul_add, mul_add]; abel
    unfold restLie
    rw [hexp Y hYω hYcl hYrl ⟨Z, d.lieZero_le_lie Z.property⟩ hZeq, ← finsum_comp_equiv E]
    refine finsum_congr fun O' => ?_
    simp only [Function.comp_apply]
    congr 1
    have h0 := hEj O' 0 Y (zero_mem d.lieCenter) hYc (by simpa using hYrl)
    simpa using h0

/-- **`restLie` preserves compact support modulo conjugation**. -/
theorem hasCompactSupportModConjLie_restLie {θ : ↥d.lie → ℂ}
    (hsupp : HasCompactSupportModConj d.G d.lie θ) :
    d.HasCompactSupportModConjLie (d.restLie θ) := by
  obtain ⟨C, hC, hCs⟩ := hsupp
  refine ⟨d.projLieZero '' C, hC.image d.continuous_projLieZero, fun X hXr hX0 => ?_⟩
  obtain ⟨g, hg, Y, hYC, hXY⟩ := hCs ⟨X, d.lieZero_le_lie X.property⟩
    (d.isRegularSS_lieZero_iff.mp hXr) hX0
  refine ⟨⟨g, hg⟩, d.projLieZero Y, ⟨Y, hYC, rfl⟩, Subtype.ext ?_⟩
  have hcenY : d.cenCoord (Y : d.ambient) = 0 := by
    have h1 := d.cenCoord_conj ⟨g, hg⟩ (Y : d.ambient)
    rw [← hXY, d.cenCoord_of_mem_lieZero X.property] at h1
    exact h1.symm
  rw [coe_adLie0, coe_projLieZero, hcenY, map_zero, sub_zero]
  exact hXY

/-! ## 3. Discharging `hdecomp` on `𝔤⁰` from `bp_prop_4_6_1_i` on `𝔤` -/

/-- **Scaling decomposition of Lie quasi-characters on `𝔤⁰` (BP Astérisque 418, Prop 4.6.1(i))**,
proved from `bp_prop_4_6_1_i` on `𝔤 = 𝔷 ⊕ 𝔤⁰` and `ψ`-independence
(`isLieQuasiCharacter_lieZero_of_addChar`). Holds for every `d : GGPData F` (no hyperbolic-plane
exclusion is needed). -/
theorem exists_decomp_lieZero (ψ : NontrivialAddChar F)
    {c : F} (hc : c ≠ 0) (habs : absF c ≠ 1) {k : ℕ} (hk : 1 ≤ k)
    {θ' : ↥d.lieZero → ℂ} (hθ' : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ')
    (hsupp : d.HasCompactSupportModConjLie θ')
    (h0 : ∀ O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0),
      d.germLie0 ψ θ' 0 O = 0) :
    ∃ θ₁ θ₂ : ↥d.lieZero → ℂ,
      (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ₁) ∧
      d.HasCompactSupportModConjLie θ₁ ∧
      (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ₂) ∧
      d.HasCompactSupportModConjLie θ₂ ∧
      (∀ X : ↥d.lieZero, IsRegularSS d.lieZero (X : d.ambient) →
        θ' X = ((fun φ => GSpinGGP.lieScale c φ - φ)^[k] θ₁) X + θ₂ X) ∧
      ∃ U ∈ 𝓝 (0 : ↥d.lieZero), ∀ X ∈ U, IsRegularSS d.lieZero (X : d.ambient) → θ₂ X = 0 := by
  classical
  have hex₀ : ∃ e₀, HasGermExpansionLie d.G d.lieZero d.bilin ψ θ' 0 e₀ :=
    hθ'.2 0 (isSS_zero F)
  have he₀zero : ∀ O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0),
      hex₀.choose O = 0 := fun O hO => by
    have h := h0 O hO
    simp only [germLie0, germLie, hO, hex₀, ↓reduceIte, ↓reduceDIte] at h
    exact h
  obtain ⟨e, he, he0⟩ := d.hasGermExpansionLie_extLie_zero ψ hex₀.choose_spec he₀zero
  obtain ⟨θ1Full, θ2Full, hq₁, hc₁, hq₂, hc₂, heq, U, hU, hU0⟩ :=
    bp_prop_4_6_1_i d ψ hc habs hk (d.isLieQuasiCharacter_extLie ψ hθ')
      (d.hasCompactSupportModConj_extLie hsupp) he he0
  refine ⟨d.restLie θ1Full, d.restLie θ2Full,
    fun ψ' => d.isLieQuasiCharacter_lieZero_of_addChar ψ ψ' (d.isLieQuasiCharacter_restLie ψ hq₁),
    d.hasCompactSupportModConjLie_restLie hc₁,
    fun ψ' => d.isLieQuasiCharacter_lieZero_of_addChar ψ ψ' (d.isLieQuasiCharacter_restLie ψ hq₂),
    d.hasCompactSupportModConjLie_restLie hc₂,
    fun X hXr => ?_, ?_⟩
  · have h := heq ⟨X, d.lieZero_le_lie X.property⟩ (d.isRegularSS_lieZero_iff.mp hXr)
    have hlhs : d.extLie θ' ⟨X, d.lieZero_le_lie X.property⟩ = θ' X :=
      congrFun (d.restLie_extLie θ') X
    rw [hlhs] at h
    rw [h, ← d.restLie_iterate_lieScale_sub c k θ1Full]
    rfl
  · let incl : ↥d.lieZero → ↥d.lie := fun X => ⟨(X : d.ambient), d.lieZero_le_lie X.property⟩
    have hincl : Continuous incl := Continuous.subtype_mk continuous_subtypeVal _
    have hincl0 : incl 0 = 0 := Subtype.ext rfl
    refine ⟨incl ⁻¹' U, hincl.continuousAt.preimage_mem_nhds (hincl0.symm ▸ hU),
      fun X hX hXr => hU0 (incl X) hX (d.isRegularSS_lieZero_iff.mp hXr)⟩

/-- Direct corollary of `bp_prop_4_6_1_i` on `𝔤 = d.lie` with the `germLie = 0` hypothesis
(no uniqueness axiom needed: `germLie` selects a local expansion whose regular coefficients
vanish). -/
theorem bp_prop_4_6_1_i_of_germLie (ψ : NontrivialAddChar F)
    {c : F} (hc : c ≠ 0) (habs : absF c ≠ 1) {k : ℕ} (hk : 1 ≤ k)
    {θ : ↥d.lie → ℂ} (hθ : IsLieQuasiCharacter d.G d.lie d.bilin ψ θ)
    (hsupp : HasCompactSupportModConj d.G d.lie θ)
    (h0 : ∀ O ∈ NilReg (lieGrpCentralizer d.G 0) (lieCentralizer d.lie 0),
      germLie d.G d.lie d.bilin ψ θ 0 O = 0) :
    ∃ θ₁ θ₂ : ↥d.lie → ℂ,
      IsLieQuasiCharacter d.G d.lie d.bilin ψ θ₁ ∧ HasCompactSupportModConj d.G d.lie θ₁ ∧
      IsLieQuasiCharacter d.G d.lie d.bilin ψ θ₂ ∧ HasCompactSupportModConj d.G d.lie θ₂ ∧
      (∀ X : ↥d.lie, IsRegularSS d.lie (X : d.ambient) →
        θ X = ((fun φ => GSpinGGP.lieScale c φ - φ)^[k] θ₁) X + θ₂ X) ∧
      ∃ U ∈ 𝓝 (0 : ↥d.lie), ∀ X ∈ U, IsRegularSS d.lie (X : d.ambient) → θ₂ X = 0 := by
  classical
  have hex : ∃ e, HasGermExpansionLie d.G d.lie d.bilin ψ θ 0 e := hθ.2 0 (isSS_zero F)
  exact bp_prop_4_6_1_i d ψ hc habs hk hθ hsupp hex.choose_spec fun O hO => by
    have h := h0 O hO
    simp only [germLie, hO, hex, ↓reduceIte, ↓reduceDIte] at h
    exact h

end GGPData

end GSpinGGP
