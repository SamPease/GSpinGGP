/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.WavePacket
import GSpinGGP.GGP.WeightVM

/-!
# Unramified twists with a fixed central character

Let `M` be a Levi subgroup of `G`, `P = MU`, and `π_ν = i_P^G(σ_{iν})` for `ν ∈ a*_M`.  The group
`A_G(F)` acts on `π_ν` through the character `a ↦ χ(a) e^{i⟨ν, H_M(a)⟩}`, if it acts on `π_0` by
`χ` (`ParIndData.hasCentralChar_unramTwist`).  So the `π_ν` with central character `χ` are those with
`ν` in

* `ReducedLeviDatum.chiSlice`: the `ν` with `e^{i⟨ν, H_M(a)⟩} = 1` for all `a ∈ A_G(F)`.

This group contains `ReducedLeviDatum.aMGDual`, the space `(a_M^G)^*` of the `ν` orthogonal to
`a_G`, as its identity component.  It may be larger than `(a_M^G)^* + 𝒜^∨_{M,F}`: `H_M(A_G(F))` is
in general a proper subgroup of finite index in the projection of `H_M(M(F))` to `a_G`.

`a*_M` is the sum of `(a_M^G)^*` and of the space of the `β` supported on the central coordinates
(`IsCentralCoord`), for which `e^{i⟨β, H_P(·)⟩}` is a character of `G(F)` (`twistFun_mul_of_central`).
Twisting by such a character carries intertwining operators `π_ν → π_{ν'}` to intertwining operators
`π_{ν+β} → π_{ν'+β}`.  This is used to extend a section over `chiSlice` to all of `a*_M`
(`ParIndData.extendSection`, `exists_extendSection`): with `ν = ν₀ + β`,

  `T̃_ν = ∑_λ c(β − λ) T_{ν₀ + λ}`,

`λ` in the lattice `centralLattice` of the central `λ ∈ chiSlice` and `c` a smooth function supported
near `0` with `c(0) = 1`.

**Three cases.**  The definitions `chiSlice`, `aMGDual`, `centralPart`, `IsIntertwiningInvariantOn`
make sense over the three fields.  Over `ℝ` and `ℂ`, `H_M(A_G(F)) = a_G`, so `chiSlice = aMGDual`, the
lattice is `0` and `T̃_ν = c(β) T_{ν₀}`.  `IsBiInvariantSectionOn` is non-archimedean, like
`IsBiInvariantSection`; its real counterpart is described in `GGP/ParIndCompact.lean`.  The file has
the binder of `GGP/ParIndCompact.lean`.
-/

noncomputable section

open Topology MeasureTheory Module
open scoped Real ContDiff

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-! ## 1. `A_G ⊆ M` and characters of `G(F)` -/

section FlagLevi

variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {Q : QuadraticForm F V} {Fl : IsotropicFlag Q} {ι : Type*} [Fintype ι] {b : Basis ι F V}
  {wt : ι → ℤ}

/-- **The centre of `GSpin` lies in every flag Levi subgroup**: a central element commutes with the
lifts of the one-weight cocharacters (`exists_oneWt_lift`), hence preserves the weight spaces. -/
theorem _root_.GSpinGGP.IsFlagSplitting.center_le_flagLevi (hQ : IsNondeg Q)
    (hs : IsFlagSplitting Fl b wt) : Subgroup.center (GSpin Q) ≤ flagLevi (Q := Q) b wt := by
  intro z hz
  refine mem_flagLevi_iff.2 fun j i hij => ?_
  obtain ⟨τ, hτ0, hτ1⟩ := NormedField.exists_norm_lt_one F
  have hτ : τ ≠ 0 := norm_pos_iff.1 hτ0
  -- a weight `w ≠ 0` whose cocharacter separates `wt i` and `wt j`
  obtain ⟨w, hw⟩ : ∃ w : ℤ, oneWt w (wt i) ≠ oneWt w (wt j) := by
    by_cases h : wt j = 0
    · refine ⟨wt i, ?_⟩
      unfold oneWt
      split_ifs <;> omega
    · refine ⟨wt j, ?_⟩
      unfold oneWt
      split_ifs <;> omega
  obtain ⟨T, hT⟩ := hs.exists_oneWt_lift hQ w hτ
  have h1 : specP Q T (specP Q z (b j)) = τ ^ oneWt w (wt j) • specP Q z (b j) := by
    rw [← specP_mul_apply, Subgroup.mem_center_iff.1 hz T, specP_mul_apply, hT, map_smul]
  have h2 : ∀ v, b.repr (specP Q T v) i = τ ^ oneWt w (wt i) * b.repr v i := by
    intro v
    have h : b.coord i ∘ₗ (specP Q T : V →ₗ[F] V) = τ ^ oneWt w (wt i) • b.coord i := by
      refine b.ext fun k => ?_
      by_cases hk : k = i
      · subst hk; simp [hT]
      · simp [hT, hk]
    exact LinearMap.congr_fun h v
  have h3 := h2 (specP Q z (b j))
  rw [h1, map_smul, smul_apply, smul_eq_mul] at h3
  by_contra hne
  refine hw (zpow_right_injective₀ hτ0 hτ1.ne ?_)
  change ‖τ‖ ^ _ = ‖τ‖ ^ _
  rw [← norm_zpow, ← norm_zpow, ← mul_right_cancel₀ hne h3]

end FlagLevi

namespace ReducedLeviDatum

variable (L : d.ReducedLeviDatum)

/-- **`A_G(F) ⊆ M(F)`.** -/
theorem AG_le_M : d.AG ≤ L.M := by
  rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
  exact ⟨L.hsW.center_le_flagLevi d.nondeg (splitCentralGSpin_le_center _ h1),
    L.hsV.center_le_flagLevi d.nondeg_QV (splitCentralGSpin_le_center _ h2)⟩

/-- `a ∈ A_G(F)` as an element of `M(F)`. -/
abbrev ofAG (a : ↥d.AG) : ↥L.M := ⟨a, L.AG_le_M a.2⟩

/-- **A central coordinate character `χ_c` of `M(F)` extends to a character of `G(F)`**: for the
`GSpin`-coordinates this is `detChar`; for a `GL`-coordinate the factor of `G` is a hyperbolic plane,
and is contained in `A_G`. -/
theorem exists_char_extension {c : L.Coord} (hc : L.IsCentralCoord c) :
    ∃ φ : ↥d.G →* Fˣ, Continuous (fun g => ((φ g : Fˣ) : F)) ∧ ∀ m : ↥L.M, φ m = L.char c m := by
  rcases c with (i | _) | (i | _)
  · have hAG : ∀ g : ↥d.G, d.pair (d.fst g, 1) ∈ L.M := fun g => L.AG_le_M ⟨_, ⟨by
      rw [splitCentralGSpin, ite_eq_left_of_eq_true _ _ (eq_true (show IsHypPlane d.QW from hc))]
      trivial, Subgroup.one_mem _⟩, rfl⟩
    let j : ↥d.G →* ↥L.M := (d.pair.comp (d.fst.prod 1)).codRestrict L.M hAG
    have hj : Continuous j :=
      (d.continuous_pair.comp (d.continuous_fst.prodMk continuous_const)).subtype_mk _
    refine ⟨(L.char (Sum.inl (Sum.inl i))).comp j, (L.continuous_char (Sum.inl (Sum.inl i))).comp hj, fun m => ?_⟩
    exact congrArg (wtDet (Q := d.QW) L.bW L.wtW ((i : ℤ) + 1)) (Subtype.ext (d.fst_pair _))
  · exact ⟨(detChar d.QW).comp d.fst, (continuous_detChar d.QW).comp d.continuous_fst,
      fun _ => rfl⟩
  · have hAG : ∀ g : ↥d.G, d.pair (1, d.snd g) ∈ L.M := fun g => L.AG_le_M ⟨_, ⟨
      Subgroup.one_mem _, by
      rw [splitCentralGSpin, ite_eq_left_of_eq_true _ _ (eq_true (show IsHypPlane d.QV from hc))]
      trivial⟩, rfl⟩
    let j : ↥d.G →* ↥L.M := (d.pair.comp ((1 : ↥d.G →* GSpin d.QW).prod d.snd)).codRestrict L.M hAG
    have hj : Continuous j :=
      (d.continuous_pair.comp (continuous_const.prodMk d.continuous_snd)).subtype_mk _
    refine ⟨(L.char (Sum.inr (Sum.inl i))).comp j, (L.continuous_char (Sum.inr (Sum.inl i))).comp hj, fun m => ?_⟩
    exact congrArg (wtDet (Q := d.QV) L.bV L.wtV ((i : ℤ) + 1)) (Subtype.ext (d.snd_pair _))
  · exact ⟨(detChar d.QV).comp d.snd, (continuous_detChar d.QV).comp d.continuous_snd,
      fun _ => rfl⟩

/-- **The central coordinates of `H_P` are homomorphisms on `G(F)`.** -/
theorem hP_mul_apply {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV} (hL : d.IsLevi FW FV L.M)
    {K : Subgroup ↥d.G} (hKc : IsCompact (K : Set ↥d.G))
    (hPK : ∀ g : ↥d.G, ∃ p ∈ d.whittB FW FV, ∃ k ∈ K, g = p * k) {c : L.Coord}
    (hc : L.IsCentralCoord c) (g h : ↥d.G) :
    L.hP hL K hKc hPK (g * h) c = L.hP hL K hKc hPK g c + L.hP hL K hKc hPK h c := by
  obtain ⟨φ, hφ, hφM⟩ := L.exists_char_extension hc
  have key : ∀ g, L.hP hL K hKc hPK g c = Real.log ‖((φ g : Fˣ) : F)‖ := by
    intro g
    obtain ⟨p, hp, k, hk, rfl⟩ := hPK g
    rw [L.hP_eq hL hKc hPK ⟨p, hp⟩ hk]
    set m := hL.proj ⟨p, hp⟩
    have hu : (m : ↥d.G)⁻¹ * p ∈ d.whittU FW FV := hL.inv_proj_mul_mem _
    obtain ⟨C, hC, hCu⟩ := d.exists_isCompact_zpow_of_mem_whittU hu
    have h1 := norm_char_eq_one_of_zpow_mem_compact φ hφ hC hCu
    have h2 := norm_char_eq_one_of_zpow_mem_compact φ hφ hKc fun n => K.zpow_mem hk n
    have h3 : p * k = (m : ↥d.G) * ((m : ↥d.G)⁻¹ * p) * k := by group
    rw [h3, map_mul, map_mul, Units.val_mul, Units.val_mul, norm_mul, norm_mul, h1, h2, mul_one,
      mul_one, hφM]
    rfl
  rw [key, key, key, map_mul, Units.val_mul, norm_mul,
    Real.log_mul (norm_ne_zero_iff.2 (φ g).ne_zero) (norm_ne_zero_iff.2 (φ h).ne_zero)]

/-! ## 2. The slice -/

/-- **The twists that do not change the central character**: the `ν ∈ a*_M` with
`e^{i⟨ν, H_M(a)⟩} = 1` for all `a ∈ A_G(F)`. -/
def chiSlice : AddSubgroup L.aMDual where
  carrier := {ν | ∀ a : ↥d.AG, L.unitaryUnramChar ν (L.ofAG a) = 1}
  zero_mem' := fun a => by simp
  add_mem' := fun {ν ν'} h h' a => by
    rw [unitaryUnramChar_add, mul_apply, h a, h' a, one_mul]
  neg_mem' := fun {ν} h a => by
    have h1 := h a
    rw [unitaryUnramChar_apply] at h1 ⊢
    rw [dualPair_neg_left, Circle.exp_neg, h1, inv_one]

theorem mem_chiSlice_iff {ν : L.aMDual} :
    ν ∈ L.chiSlice ↔ ∀ a : ↥d.AG, L.unitaryUnramChar ν (L.ofAG a) = 1 := Iff.rfl

/-- `𝒜^∨_{M,F}` is contained in the slice. -/
theorem dualLattice_le_chiSlice : L.dualLattice ≤ L.chiSlice := fun ν hν a => by
  rw [(L.unitaryUnramChar_eq_one_iff ν).2 hν]; rfl

/-- **`(a_M^G)^*`**: the `ν ∈ a*_M` orthogonal to `a_G`. -/
def aMGDual : Submodule ℝ L.aMDual where
  carrier := {ν | ∀ H ∈ L.aG, L.dualPair ν H = 0}
  zero_mem' := fun _ _ => L.dualPair_zero_left _
  add_mem' := fun h h' H hH => by rw [dualPair_add_left, h H hH, h' H hH, add_zero]
  smul_mem' := fun a ν h H hH => by
    have h1 : L.dualPair (a • ν) H = a * L.dualPair ν H := by
      simp only [dualPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [h1, h H hH, mul_zero]

theorem HM_ofAG_mem_aG (a : ↥d.AG) : L.HM (L.ofAG a) ∈ L.aG :=
  Submodule.subset_span ⟨⟨L.ofAG a, a.2⟩, rfl⟩

/-- `(a_M^G)^*` is the space of the `ν` whose central coordinates vanish. -/
theorem mem_aMGDual_iff {ν : L.aMDual} :
    ν ∈ L.aMGDual ↔ ∀ c, L.IsCentralCoord c → ν c = 0 := by
  refine ⟨fun h c hc => ?_, fun h H hH => Finset.sum_eq_zero fun c _ => ?_⟩
  · rw [← L.dualPair_single ν c]
    exact h _ (L.single_mem_aG hc)
  · by_cases hc : L.IsCentralCoord c
    · rw [h c hc, zero_mul]
    · rw [L.mem_aG_iff.1 hH c hc, mul_zero]

/-- `(a_M^G)^*` is contained in the slice. -/
theorem aMGDual_le_chiSlice {ν : L.aMDual} (hν : ν ∈ L.aMGDual) : ν ∈ L.chiSlice := fun a => by
  rw [unitaryUnramChar_apply, hν _ (L.HM_ofAG_mem_aG a), Circle.exp_zero]

open Classical in
/-- The projection of `a*_M` to the central coordinates, along `(a_M^G)^*`. -/
def centralPart : L.aMDual →ₗ[ℝ] L.aMDual where
  toFun ν c := if L.IsCentralCoord c then ν c else 0
  map_add' ν ν' := funext fun c => by
    by_cases hc : L.IsCentralCoord c <;> simp [hc]
  map_smul' a ν := funext fun c => by
    by_cases hc : L.IsCentralCoord c <;> simp [hc]

theorem centralPart_apply_of_not {c : L.Coord} (hc : ¬ L.IsCentralCoord c) (ν : L.aMDual) :
    L.centralPart ν c = 0 := by simp [centralPart, hc]

theorem centralPart_apply_of {c : L.Coord} (hc : L.IsCentralCoord c) (ν : L.aMDual) :
    L.centralPart ν c = ν c := by simp [centralPart, hc]

theorem sub_centralPart_mem (ν : L.aMDual) : ν - L.centralPart ν ∈ L.aMGDual :=
  L.mem_aMGDual_iff.2 fun c hc => by rw [Pi.sub_apply, L.centralPart_apply_of hc, sub_self]

/-- **The central `λ` in the slice**: the kernel of the restriction to `A_G(F)` of the characters
`e^{i⟨λ, H_G(·)⟩}` of `G(F)`. -/
def centralLattice : AddSubgroup L.aMDual where
  carrier := {l | l ∈ L.chiSlice ∧ ∀ c, ¬ L.IsCentralCoord c → l c = 0}
  zero_mem' := ⟨L.chiSlice.zero_mem, fun _ _ => rfl⟩
  add_mem' := fun h h' => ⟨L.chiSlice.add_mem h.1 h'.1, fun c hc => by
    rw [Pi.add_apply, h.2 c hc, h'.2 c hc, add_zero]⟩
  neg_mem' := fun h => ⟨L.chiSlice.neg_mem h.1, fun c hc => by
    rw [Pi.neg_apply, h.2 c hc, neg_zero]⟩

theorem centralPart_mem_centralLattice {ν : L.aMDual} (hν : ν ∈ L.chiSlice) :
    L.centralPart ν ∈ L.centralLattice := by
  refine ⟨?_, fun c hc => L.centralPart_apply_of_not hc ν⟩
  have h := L.chiSlice.sub_mem hν (L.aMGDual_le_chiSlice (L.sub_centralPart_mem ν))
  rwa [sub_sub_cancel] at h

/-- `centralLattice` is discrete: pairing with a basis of `a_G` taken in `H_M(A_G(F))` embeds it in
`(2πℤ)^n`. -/
instance discreteTopology_centralLattice : DiscreteTopology ↥L.centralLattice := by
  obtain ⟨B, hBsub, hBspan, hBli⟩ := exists_linearIndependent ℝ
    (Set.range fun m : {m : ↥L.M // (m : ↥d.G) ∈ d.AG} => L.HM m)
  have : Finite B := hBli.finite
  let f : ↥L.centralLattice → (B → AddSubgroup.zmultiples (2 * π)) := fun l H =>
    ⟨L.dualPair l H, by
      obtain ⟨m, hm⟩ := hBsub H.2
      have h : L.unitaryUnramChar l m.1 = 1 := l.2.1 ⟨m.1, m.2⟩
      rw [unitaryUnramChar_apply, Circle.exp_eq_one] at h
      obtain ⟨n, hn⟩ := h
      exact ⟨n, by show n • (2 * π) = _; rw [← hm, zsmul_eq_mul]; exact hn.symm⟩⟩
  have hf : Continuous f := continuous_pi fun H =>
    ((L.continuous_dualPair_left H).comp continuous_subtypeVal).subtype_mk _
  refine DiscreteTopology.of_continuous_injective hf fun l l' h => Subtype.ext (sub_eq_zero.1 ?_)
  have h0 : (l : L.aMDual) - l' ∈ L.aMGDual := by
    intro H hH
    have hle : L.aG ≤ LinearMap.ker (L.dualPairₗ (l - l')) := by
      rw [aG, ← hBspan, Submodule.span_le]
      intro H hH
      have := congrArg Subtype.val (congrFun h ⟨H, hH⟩)
      simp only [f] at this
      rw [SetLike.mem_coe, LinearMap.mem_ker, dualPairₗ_apply, dualPair_sub_left, this, sub_self]
    exact LinearMap.mem_ker.1 (hle hH)
  funext c
  by_cases hc : L.IsCentralCoord c
  · exact L.mem_aMGDual_iff.1 h0 c hc
  · exact (L.centralLattice.sub_mem l.2 l'.2).2 c hc

end ReducedLeviDatum

end GGPData

end GSpinGGP
