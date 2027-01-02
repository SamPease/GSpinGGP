/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LpiTransport
import GSpinGGP.GGP.CentralChar
import GSpinGGP.GGP.FrameQuotient
import GSpinGGP.GGP.PairOfSpaces

/-!
# Temperedness and the explicit intertwining for a pair of spaces

`𝓛_π` is defined for a GGP datum `c = (W, V)`.  For two quadratic spaces `X`, `Y` and a
representation `ρ` of `GSpin(X) × GSpin(Y)`, this file states temperedness and `𝓛 ≠ 0` through any
datum `c` that presents `{X, Y}` (`Presents`), and proves that the choice does not matter.

* `PairTempered QX QY ρ`: `ρ ∘ e` is tempered with a central character, for some datum presenting
  `{X, Y}`;
* `Presents.exists_isTemperedChi_iff`: for a fixed datum this says that `ρ` is weakly contained in
  the regular representation, that the split centre acts by scalars, and that the scalars `(t, t)`
  act trivially.  So it does not depend on the datum (`PairTempered.exists_isTemperedChi`);
* `PairLpiNeZero ψ QX QY ρ`: `𝓛_{ρ ∘ e} ≠ 0` for some datum presenting `{X, Y}`;
* `pairLpiNeZero_iff`: this does not depend on the datum, the central character or the Iwasawa
  decomposition.

`PairTempered` is unified.  `PairLpiNeZero` is stated over a `p`-adic field, because `GGPData.Lpi`
is; over `ℝ` and `ℂ` the statements are the same.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti Module

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F]
variable {X Y : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
  [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
  {QX : QuadraticForm F X} {QY : QuadraticForm F Y}

attribute [local instance] GSpin.locallyCompactSpace GSpin.isTopologicalGroup
  GSpin.secondCountableTopology GSpin.t2Space

/-! ## 1. Two presentations of the same pair -/

section Presents

variable [LocalField F] {c c₁ : GGPData F} {e : ↥c.G ≃ₜ* ↥(GSpin QX) × ↥(GSpin QY)}
  {e₁ : ↥c₁.G ≃ₜ* ↥(GSpin QX) × ↥(GSpin QY)}

private theorem map_trans_symm {U U₁ : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup U₁] [Module F U₁] [FiniteDimensional F U₁] {Q : QuadraticForm F U}
    {Q₁ : QuadraticForm F U₁} (h : IsNondeg Q) (h₁ : IsNondeg Q₁) (a₁ : Q₁.IsometryEquiv QX)
    (a : Q.IsometryEquiv QX) (x : ↥(GSpin Q₁)) :
    GSpin.map a.toIsometry h (GSpin.map (a₁.trans a.symm).toIsometry h₁ x) =
      GSpin.map a₁.toIsometry h₁ x := by
  have hc : a.toIsometry.comp (a₁.trans a.symm).toIsometry = a₁.toIsometry :=
    QuadraticMap.Isometry.ext fun v => a.apply_symm_apply (a₁ v)
  rw [← GSpin.map_comp _ _ h₁ h, hc]

/-- Two data presenting the same pair have isometric `W` and isometric `V`, compatibly with the two
identifications of the groups: the order is the same, because `dim W < dim V`. -/
theorem Presents.exists_isometryEquiv (h₁ : Presents c₁ QX QY e₁) (h : Presents c QX QY e) :
    ∃ (a : c₁.QW.IsometryEquiv c.QW) (b : c₁.QV.IsometryEquiv c.QV), ∀ g,
      e (c.pair (GSpin.map a.toIsometry c₁.nondeg (c₁.fst g),
        GSpin.map b.toIsometry c₁.nondeg_QV (c₁.snd g))) = e₁ g := by
  have hc := c.finrank_V
  have hc₁ := c₁.finrank_V
  rcases h₁ with ⟨a₁, b₁, h₁⟩ | ⟨a₁, b₁, h₁⟩ <;> rcases h with ⟨a, b, h⟩ | ⟨a, b, h⟩
  · refine ⟨a₁.trans a.symm, b₁.trans b.symm, fun g => ?_⟩
    rw [h, h₁, GGPData.fst_pair, GGPData.snd_pair, map_trans_symm, map_trans_symm]
  · have h1 := (a₁.trans a.symm).toLinearEquiv.finrank_eq
    have h2 := (b₁.trans b.symm).toLinearEquiv.finrank_eq
    omega
  · have h1 := (a₁.trans a.symm).toLinearEquiv.finrank_eq
    have h2 := (b₁.trans b.symm).toLinearEquiv.finrank_eq
    omega
  · refine ⟨b₁.trans b.symm, a₁.trans a.symm, fun g => ?_⟩
    rw [h, h₁, GGPData.fst_pair, GGPData.snd_pair, map_trans_symm, map_trans_symm]

/-- `A_G` of a datum presenting `{X, Y}` is the product of the two split centres. -/
theorem Presents.mem_AG_iff (h : Presents c QX QY e) (g : ↥c.G) :
    g ∈ c.AG ↔ (e g).1 ∈ splitCentralGSpin QX ∧ (e g).2 ∈ splitCentralGSpin QY := by
  have h1 : g ∈ c.AG ↔ c.fst g ∈ splitCentralGSpin c.QW ∧ c.snd g ∈ splitCentralGSpin c.QV :=
    ⟨by rintro ⟨p, hp, rfl⟩; exact hp, fun hg => ⟨(c.fst g, c.snd g), hg, c.pair_fst_snd g⟩⟩
  rw [h1]
  rcases h with ⟨a, b, h⟩ | ⟨a, b, h⟩
  · rw [h, map_mem_splitCentralGSpin_iff, map_mem_splitCentralGSpin_iff]
  · rw [h, map_mem_splitCentralGSpin_iff, map_mem_splitCentralGSpin_iff, and_comm]

omit [FiniteDimensional F X] [FiniteDimensional F Y] in
/-- `A_{G,H}` of a datum presenting `{X, Y}` is the group of the scalars `(t, t)`. -/
theorem Presents.mem_AGH_iff (h : Presents c QX QY e) (g : ↥c.G) :
    g ∈ c.AGH ↔ ∃ t : Fˣ, e g = (scalarGSpin QX t, scalarGSpin QY t) := by
  have key : ∀ t : Fˣ, e (c.diag (scalarGSpin c.QW t)) = (scalarGSpin QX t, scalarGSpin QY t) := by
    intro t
    rcases h with ⟨a, b, h⟩ | ⟨a, b, h⟩ <;>
      rw [h, c.fst_diag, c.snd_diag, c.incl_scalarGSpin, map_scalarGSpin, map_scalarGSpin]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, key t⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, e.injective ((key t).trans ht.symm)⟩

/-- **`IsTemperedChi` in terms of the pair.**  For a datum `c` presenting `{X, Y}`, the
representation `ρ` of `GSpin(X) × GSpin(Y)` is tempered with a central character on `c` if and only
if it is weakly contained in the regular representation, the split centres act by scalars, and the
scalars `(t, t)` act trivially.  Unified: every local field. -/
theorem Presents.exists_isTemperedChi_iff (h : Presents c QX QY e)
    {ρ : UnitaryRep (↥(GSpin QX) × ↥(GSpin QY))} :
    (∃ χ, c.IsTemperedChi χ (ρ.comapCME e)) ↔
      WeaklyContainedIn ρ (leftRegular (↥(GSpin QX) × ↥(GSpin QY))) ∧
        (∀ x ∈ splitCentralGSpin QX, ∀ y ∈ splitCentralGSpin QY, ∃ z : ℂ, ρ.ρ (x, y) = z • 1) ∧
          ∀ t : Fˣ, ρ.ρ (scalarGSpin QX t, scalarGSpin QY t) = 1 := by
  constructor
  · rintro ⟨χ, hχ⟩
    refine ⟨(weaklyContainedIn_comapCME_iff e ρ).1 hχ.weaklyContainedIn, fun x hx y hy => ?_,
      fun t => ?_⟩
    · have hg : e.symm (x, y) ∈ c.AG := (h.mem_AG_iff _).2 (by
        rw [e.apply_symm_apply]; exact ⟨hx, hy⟩)
      have h1 := hχ.hasCentralChar ⟨_, hg⟩
      rw [UnitaryRep.comapCME_ρ, e.apply_symm_apply] at h1
      exact ⟨_, h1⟩
    · have h1 := hχ.rho_eq_one ((h.mem_AGH_iff (e.symm (scalarGSpin QX t, scalarGSpin QY t))).2
        ⟨t, e.apply_symm_apply _⟩)
      rwa [UnitaryRep.comapCME_ρ, e.apply_symm_apply] at h1
  · rintro ⟨hw, hs, ht⟩
    have hw' := (weaklyContainedIn_comapCME_iff e ρ).2 hw
    have hz : ∀ a : ↥c.AG, ∃ z : ℂ, (ρ.comapCME e).ρ a = z • 1 := fun a =>
      let h1 := (h.mem_AG_iff _).1 a.2
      hs _ h1.1 _ h1.2
    have h1 : ∀ a ∈ c.AGH, (ρ.comapCME e).ρ a = 1 := fun a ha => by
      obtain ⟨t, ha⟩ := (h.mem_AGH_iff a).1 ha
      rw [UnitaryRep.comapCME_ρ, ha, ht]
    obtain ⟨χ, hχ⟩ := exists_centralCharOn_of_forall
      ((ρ.comapCME e).comap c.AG.subtype continuous_subtypeVal) hz h1
    exact ⟨χ, hw', hχ⟩

end Presents

/-! ## 2. Temperedness for a pair -/

section Tempered

variable [LocalField F] {ρ ρ' : UnitaryRep (↥(GSpin QX) × ↥(GSpin QY))}

/-- `ρ` is tempered with a central character, for a datum presenting `{X, Y}`.  Irreducibility is
not required.  Unified: every local field. -/
def PairTempered (QX : QuadraticForm F X) (QY : QuadraticForm F Y)
    (ρ : UnitaryRep (↥(GSpin QX) × ↥(GSpin QY))) : Prop :=
  ∃ (c : GGPData F) (e : ↥c.G ≃ₜ* ↥(GSpin QX) × ↥(GSpin QY)) (χ : CentralCharOn c),
    Presents c QX QY e ∧ c.IsTemperedChi χ (ρ.comapCME e)

/-- `PairTempered` holds for every datum presenting the pair, if it holds for one. -/
theorem PairTempered.exists_isTemperedChi (hρ : PairTempered QX QY ρ) {c : GGPData F}
    {e : ↥c.G ≃ₜ* ↥(GSpin QX) × ↥(GSpin QY)} (h : Presents c QX QY e) :
    ∃ χ, c.IsTemperedChi χ (ρ.comapCME e) := by
  obtain ⟨c₁, e₁, χ₁, h₁, hρ⟩ := hρ
  exact h.exists_isTemperedChi_iff.2 (h₁.exists_isTemperedChi_iff.1 ⟨χ₁, hρ⟩)

/-- `PairTempered` depends only on the class of `ρ`. -/
theorem PairTempered.congr (hρ : PairTempered QX QY ρ) (h : ρ.IsEquivalent ρ') :
    PairTempered QX QY ρ' := by
  obtain ⟨c, e, χ, he, hρ⟩ := hρ
  obtain ⟨U, hU⟩ := h.symm
  exact ⟨c, e, χ, he, hρ.of_isometry U.toLinearIsometry fun g v => hU (e g) v⟩

theorem pairTempered_congr (h : ρ.IsEquivalent ρ') :
    PairTempered QX QY ρ ↔ PairTempered QX QY ρ' :=
  ⟨fun hρ => hρ.congr h, fun hρ => hρ.congr h.symm⟩

theorem PairTempered.swap (hρ : PairTempered QX QY ρ) : PairTempered QY QX ρ.swap := by
  obtain ⟨c, e, χ, he, hρ⟩ := hρ
  exact ⟨c, _, χ, he.swap, hρ.of_isometry LinearIsometry.id fun _ _ => rfl⟩

/-- The order of the two spaces does not matter. -/
theorem pairTempered_swap_iff : PairTempered QY QX ρ.swap ↔ PairTempered QX QY ρ :=
  ⟨fun h => h.swap, fun h => h.swap⟩

omit [FiniteDimensional F X] [FiniteDimensional F Y] in
/-- Both spaces are nondegenerate.  Unified: every local field. -/
theorem PairTempered.isNondeg (hρ : PairTempered QX QY ρ) : IsNondeg QX ∧ IsNondeg QY :=
  let ⟨_, _, _, hc, _⟩ := hρ
  hc.isNondeg

omit [FiniteDimensional F X] [FiniteDimensional F Y] in
/-- The dimensions of the two spaces differ by an odd number.  Unified: every local field. -/
theorem PairTempered.finrank_eq (hρ : PairTempered QX QY ρ) :
    ∃ r, finrank F Y = finrank F X + (2 * r + 1) ∨ finrank F X = finrank F Y + (2 * r + 1) := by
  obtain ⟨d, i, χ, hc, -⟩ := hρ
  have hd := d.finrank_V
  rcases hc with ⟨a, b, -⟩ | ⟨a, b, -⟩ <;> have h1 := a.toLinearEquiv.finrank_eq <;>
    have h2 := b.toLinearEquiv.finrank_eq
  · exact ⟨d.r, .inl (by omega)⟩
  · exact ⟨d.r, .inr (by omega)⟩

end Tempered

/-! ## 3. `𝓛 ≠ 0` for a pair -/

section Lpi

variable [PAdicField F] {ψ : NontrivialAddChar F} {ρ ρ' : UnitaryRep (↥(GSpin QX) × ↥(GSpin QY))}

/-- `𝓛_ρ ≠ 0`, for a datum presenting `{X, Y}`.  It is stated over a `p`-adic field because
`GGPData.Lpi` is; the statement over `ℝ` and `ℂ` is the same. -/
def PairLpiNeZero (ψ : NontrivialAddChar F) (QX : QuadraticForm F X) (QY : QuadraticForm F Y)
    (ρ : UnitaryRep (↥(GSpin QX) × ↥(GSpin QY))) : Prop :=
  ∃ (c : GGPData F) (e : ↥c.G ≃ₜ* ↥(GSpin QX) × ↥(GSpin QY)) (χ : CentralCharOn c)
    (IW : c.IwasawaDatum), Presents c QX QY e ∧ c.IsTemperedChi χ (ρ.comapCME e) ∧
      c.LpiNeZero χ ψ IW (ρ.comapCME e)

/-- **The choice of the datum does not matter.** -/
theorem pairLpiNeZero_iff {c : GGPData F} {e : ↥c.G ≃ₜ* ↥(GSpin QX) × ↥(GSpin QY)}
    {χ : CentralCharOn c} (he : Presents c QX QY e) (hρ : c.IsTemperedChi χ (ρ.comapCME e))
    (IW : c.IwasawaDatum) : PairLpiNeZero ψ QX QY ρ ↔ c.LpiNeZero χ ψ IW (ρ.comapCME e) := by
  refine ⟨?_, fun h => ⟨c, e, χ, IW, he, hρ, h⟩⟩
  rintro ⟨c₁, e₁, χ₁, IW₁, he₁, hρ₁, h⟩
  obtain ⟨a, b, hab⟩ := he₁.exists_isometryEquiv he
  refine (GGPData.lpiNeZero_iff_of_isometryEquiv a b hρ₁ hρ (.refl ℂ ρ.H) (fun g v => ?_)
    ψ IW₁ IW).1 h
  exact congrArg (fun x => ρ.ρ x v) (hab g)

/-- `𝓛_ρ ≠ 0` depends only on the class of `ρ`. -/
theorem PairLpiNeZero.congr (hρ : PairLpiNeZero ψ QX QY ρ) (h : ρ.IsEquivalent ρ') :
    PairLpiNeZero ψ QX QY ρ' := by
  obtain ⟨c, e, χ, IW, he, hρ, hL⟩ := hρ
  obtain ⟨U, hU⟩ := h
  have hE : (ρ.comapCME e).IsEquivalent (ρ'.comapCME e) := ⟨U, fun g v => hU (e g) v⟩
  obtain ⟨U', hU'⟩ := hE.symm
  exact ⟨c, e, χ, IW, he, hρ.of_isometry U'.toLinearIsometry hU',
    (GGPData.exists_Lpi_ne_zero_iff_of_isEquivalent χ ψ IW hE).1 hL⟩

theorem pairLpiNeZero_congr (h : ρ.IsEquivalent ρ') :
    PairLpiNeZero ψ QX QY ρ ↔ PairLpiNeZero ψ QX QY ρ' :=
  ⟨fun hρ => hρ.congr h, fun hρ => hρ.congr h.symm⟩

private theorem PairLpiNeZero.swap (hρ : PairLpiNeZero ψ QX QY ρ) :
    PairLpiNeZero ψ QY QX ρ.swap := by
  obtain ⟨c, e, χ, IW, he, hρ, hL⟩ := hρ
  exact ⟨c, _, χ, IW, he.swap, hρ.of_isometry LinearIsometry.id fun _ _ => rfl, hL⟩

/-- The order of the two spaces does not matter. -/
theorem pairLpiNeZero_swap_iff : PairLpiNeZero ψ QY QX ρ.swap ↔ PairLpiNeZero ψ QX QY ρ :=
  ⟨fun h => h.swap, fun h => h.swap⟩

end Lpi

end GSpinGGP
