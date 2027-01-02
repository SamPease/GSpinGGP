/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.DiscreteSubgroup
import GSpinGGP.GGP.QuadClassify
import GSpinGGP.GGP.WavePacket
import GSpinGGP.GGP.WeightVM

/-!
# Unramified twists with a fixed central character

Let `M` be a Levi subgroup of `G`, `P = MU`, and `π_ν = i_P^G(σ_{iν})` for `ν ∈ a*_M`.  The group
`A_G(F)` acts on `π_ν` through the character `a ↦ χ(a) e^{i⟨ν, H_M(a)⟩}`, if it acts on `π_0` by
`χ` (`ParIndData.hasCentralChar_unramTwist`).  So the `π_ν` with central character `χ` are those
with `ν` in

* `ReducedLeviDatum.chiSlice`: the `ν` with `e^{i⟨ν, H_M(a)⟩} = 1` for all `a ∈ A_G(F)`; its image
  in the torus `i a*_{M,F}` is the compact group `ReducedLeviDatum.chiTorus`.

This group contains `ReducedLeviDatum.aMGDual`, the space `(a_M^G)^*` of the `ν` orthogonal to
`a_G`, as its identity component.  It may be larger than `(a_M^G)^* + 𝒜^∨_{M,F}`: `H_M(A_G(F))` is
in general a proper subgroup of finite index in the projection of `H_M(M(F))` to `a_G`.

`a*_M` is the sum of `(a_M^G)^*` and of the space of the `β` supported on the central coordinates
(`IsCentralCoord`), for which `e^{i⟨β, H_P(·)⟩}` is a character of `G(F)`
(`twistFun_mul_of_central`). Twisting by such a character carries intertwining operators
`π_ν → π_{ν'}` to intertwining operators
`π_{ν+β} → π_{ν'+β}`.  This is used to extend a section over `chiSlice` to all of `a*_M`
(`ParIndData.extendSection`, `exists_extendSection`): with `ν = ν₀ + β`,

  `T̃_ν = ∑_λ c(β − λ) T_{ν₀ + λ}`,

`λ` in the lattice `centralLattice` of the central `λ ∈ chiSlice` and `c` a smooth function
supported near `0` with `c(0) = 1`.

**Three cases.**  The definitions `chiSlice`, `aMGDual`, `centralPart`, `IsIntertwiningInvariantOn`
make sense over the three fields.  Over `ℝ` and `ℂ`, `H_M(A_G(F)) = a_G`, so `chiSlice = aMGDual`,
the lattice is `0` and `T̃_ν = c(β) T_{ν₀}`.  `IsBiInvariantSectionOn` is non-archimedean, like
`IsBiInvariantSection`; its real counterpart is described in `GGP/ParIndCompact.lean`.  The file has
the binder of `GGP/ParIndCompact.lean`.
-/

noncomputable section

open Topology MeasureTheory Module
open scoped Real ContDiff

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-! ## 1. `A_G ⊆ A_M ⊆ M` and characters of `G(F)` -/

/-- **The split centre of `GSpin(V)` acts by a scalar on each weight space** and trivially on the
one of weight `0`, if the latter is not a hyperbolic plane. -/
theorem _root_.GSpinGGP.IsFlagSplitting.splitCentralGSpin_le_wtScalar {V ι : Type*}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {Q : QuadraticForm F V}
    {Fl : IsotropicFlag Q} [Fintype ι] {b : Basis ι F V} {wt : ι → ℤ}
    (hQ : IsNondeg Q) (hs : IsFlagSplitting Fl b wt)
    (h0 : ¬ IsHypPlane (Q.comp (wtSpan b wt 0).subtype)) :
    splitCentralGSpin Q ≤ wtScalar Q b wt := by
  classical
  intro g hg
  by_cases hH : IsHypPlane Q
  swap
  · rw [splitCentralGSpin, ite_eq_right hH] at hg
    obtain ⟨c, rfl⟩ := hg
    exact ⟨1, rfl, fun j => by simp [specP_scalarGSpin_eq_one]⟩
  -- on a hyperbolic plane there are two weights, `w` and `-w ≠ w`
  obtain ⟨j, hj⟩ : ∃ j, wt j ≠ 0 := by
    by_contra! h
    have htop : wtSpan b wt 0 = ⊤ := by simp [wtSpan, h, b.span_eq]
    exact h0 (isHypPlane_of_isometryEquiv
      (⟨(LinearEquiv.ofTop _ htop).symm, fun _ => rfl⟩ : Q.IsometryEquiv _) hH)
  obtain ⟨k, hk⟩ : ∃ k, wt k = -wt j := by
    have h : 0 < Fintype.card {i // wt i = wt j} := Fintype.card_pos_iff.2 ⟨⟨j, rfl⟩⟩
    rw [← hs.card_wt_neg hQ] at h
    obtain ⟨k, hk⟩ := Fintype.card_pos_iff.1 h
    exact ⟨k, hk⟩
  have hjk : j ≠ k := by rintro rfl; omega
  have huniv (i : ι) : i = j ∨ i = k := by
    have h : ({j, k} : Finset ι) = Finset.univ := Finset.eq_univ_of_card _ <| by
      rw [Finset.card_pair hjk, ← finrank_eq_card_basis b, hH.1]
    have hi := Finset.mem_univ i
    rw [← h] at hi
    simpa using hi
  have hinj {i l : ι} (h : wt i = wt l) : i = l := by
    rcases huniv i with rfl | rfl <;> rcases huniv l with rfl | rfl <;> first | rfl | omega
  have hg' := mem_flagLevi_iff.1 (hs.center_le_flagLevi hQ (splitCentralGSpin_le_center _ hg))
  refine ⟨fun w => if w = 0 then 1 else ∑ i, if wt i = w then b.repr (specP Q g (b i)) i else 0,
    by simp, fun i => ?_⟩
  have hi : wt i ≠ 0 := by rcases huniv i with rfl | rfl <;> omega
  have hsum : (∑ l, if wt l = wt i then b.repr (specP Q g (b l)) l else 0) =
      b.repr (specP Q g (b i)) i :=
    (Finset.sum_eq_single i (fun l _ hl => ite_eq_right fun h => hl (hinj h)) (by simp)).trans
      (ite_eq_left rfl)
  simp only [ite_eq_right hi, hsum]
  refine b.repr.injective (Finsupp.ext fun l => ?_)
  by_cases hl : l = i
  · subst hl; simp
  · rw [hg' i l fun h => hl (hinj h)]
    simp [Finsupp.single_eq_of_ne hl]

namespace ReducedLeviDatum

variable (L : d.ReducedLeviDatum)

/-- **`A_G(F) ⊆ M(F)`.** -/
theorem AG_le_M : d.AG ≤ L.M := by
  rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
  exact ⟨L.hsW.center_le_flagLevi d.nondeg (splitCentralGSpin_le_center _ h1),
    L.hsV.center_le_flagLevi d.nondeg_QV (splitCentralGSpin_le_center _ h2)⟩

/-- **`A_G(F) ⊆ A_M(F)`.** -/
theorem AG_le_AMF : d.AG ≤ L.AMF := by
  rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
  exact ⟨p, ⟨L.hsW.splitCentralGSpin_le_wtScalar d.nondeg L.reducedW h1,
    L.hsV.splitCentralGSpin_le_wtScalar d.nondeg_QV L.reducedV h2⟩, rfl⟩

/-- `a ∈ A_G(F)` as an element of `M(F)`. -/
abbrev ofAG (a : ↥d.AG) : ↥L.M := ⟨a, L.AG_le_M a.2⟩

/-- If a continuous endomorphism `e` of `G(F)` with values in `M(F)` preserves `χ_c` on `M(F)`, then
`χ_c ∘ e` is an extension of `χ_c`. -/
private theorem exists_char_extension_of_endo {c : L.Coord} (e : ↥d.G →* ↥d.G) (he : Continuous e)
    (hM : ∀ g, e g ∈ L.M) (h : ∀ m : ↥L.M, L.char c ⟨e m, hM m⟩ = L.char c m) :
    ∃ φ : ↥d.G →* Fˣ, Continuous (fun g => ((φ g : Fˣ) : F)) ∧ ∀ m : ↥L.M, φ m = L.char c m :=
  ⟨(L.char c).comp (e.codRestrict L.M hM), (L.continuous_char c).comp (he.subtype_mk hM), h⟩

/-- **A central coordinate character `χ_c` of `M(F)` extends to a character of `G(F)`**: for the
`GSpin`-coordinates this is `detChar`; for a `GL`-coordinate the factor of `G` is a hyperbolic
plane, and is contained in `A_G`. -/
theorem exists_char_extension {c : L.Coord} (hc : L.IsCentralCoord c) :
    ∃ φ : ↥d.G →* Fˣ, Continuous (fun g => ((φ g : Fˣ) : F)) ∧ ∀ m : ↥L.M, φ m = L.char c m := by
  rcases c with (i | _) | (i | _)
  · refine L.exists_char_extension_of_endo (d.pair.comp (d.fst.prod 1))
      (d.continuous_pair.comp (d.continuous_fst.prodMk continuous_const))
      (fun g => L.AG_le_M ⟨_, ⟨?_, Subgroup.one_mem _⟩, rfl⟩) fun m =>
        congrArg (wtDet (Q := d.QW) L.bW L.wtW ((i : ℤ) + 1)) (Subtype.ext (d.fst_pair _))
    rw [splitCentralGSpin, ite_eq_left_of_eq_true _ _ (eq_true (show IsHypPlane d.QW from hc))]
    trivial
  · exact ⟨(detChar d.QW).comp d.fst, (continuous_detChar d.QW).comp d.continuous_fst,
      fun _ => rfl⟩
  · refine L.exists_char_extension_of_endo (d.pair.comp ((1 : ↥d.G →* GSpin d.QW).prod d.snd))
      (d.continuous_pair.comp (continuous_const.prodMk d.continuous_snd))
      (fun g => L.AG_le_M ⟨_, ⟨Subgroup.one_mem _, ?_⟩, rfl⟩) fun m =>
        congrArg (wtDet (Q := d.QV) L.bV L.wtV ((i : ℤ) + 1)) (Subtype.ext (d.snd_pair _))
    rw [splitCentralGSpin, ite_eq_left_of_eq_true _ _ (eq_true (show IsHypPlane d.QV from hc))]
    trivial
  · exact ⟨(detChar d.QV).comp d.snd, (continuous_detChar d.QV).comp d.continuous_snd,
      fun _ => rfl⟩

/-- **A central coordinate of `H_P` is `log |φ|` for a character `φ` of `G(F)`.** -/
theorem exists_hP_apply_eq_log {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (hL : d.IsLevi FW FV L.M) {K : Subgroup ↥d.G} (hKc : IsCompact (K : Set ↥d.G))
    (hPK : ∀ g : ↥d.G, ∃ p ∈ d.whittB FW FV, ∃ k ∈ K, g = p * k) {c : L.Coord}
    (hc : L.IsCentralCoord c) :
    ∃ φ : ↥d.G →* Fˣ, Continuous (fun g => ((φ g : Fˣ) : F)) ∧
      ∀ g, L.hP hL K hKc hPK g c = Real.log ‖((φ g : Fˣ) : F)‖ := by
  obtain ⟨φ, hφ, hφM⟩ := L.exists_char_extension hc
  refine ⟨φ, hφ, fun g => ?_⟩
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

/-- **The central coordinates of `H_P` are homomorphisms on `G(F)`.** -/
theorem hP_mul_apply {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV} (hL : d.IsLevi FW FV L.M)
    {K : Subgroup ↥d.G} (hKc : IsCompact (K : Set ↥d.G))
    (hPK : ∀ g : ↥d.G, ∃ p ∈ d.whittB FW FV, ∃ k ∈ K, g = p * k) {c : L.Coord}
    (hc : L.IsCentralCoord c) (g h : ↥d.G) :
    L.hP hL K hKc hPK (g * h) c = L.hP hL K hKc hPK g c + L.hP hL K hKc hPK h c := by
  obtain ⟨φ, -, key⟩ := L.exists_hP_apply_eq_log hL hKc hPK hc
  rw [key, key, key, map_mul, Units.val_mul, norm_mul,
    Real.log_mul (norm_ne_zero_iff.2 (φ g).ne_zero) (norm_ne_zero_iff.2 (φ h).ne_zero)]

/-- The central coordinates of `H_P` vanish on compact subgroups. -/
theorem hP_apply_eq_zero {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (hL : d.IsLevi FW FV L.M) {K : Subgroup ↥d.G} (hKc : IsCompact (K : Set ↥d.G))
    (hPK : ∀ g : ↥d.G, ∃ p ∈ d.whittB FW FV, ∃ k ∈ K, g = p * k) {c : L.Coord}
    (hc : L.IsCentralCoord c) {K' : Subgroup ↥d.G} (hK' : IsCompact (K' : Set ↥d.G)) {k : ↥d.G}
    (hk : k ∈ K') : L.hP hL K hKc hPK k c = 0 := by
  obtain ⟨φ, hφ, key⟩ := L.exists_hP_apply_eq_log hL hKc hPK hc
  rw [key, norm_char_eq_one_of_zpow_mem_compact φ hφ hK' fun n => K'.zpow_mem hk n, Real.log_one]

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

/-- **The slice in the torus `i a*_{M,F}`**: the classes of the `ν` in the slice, i.e. the unitary
unramified characters of `M(F)` that are trivial on `A_G(F)`. -/
def chiTorus : AddSubgroup L.iaMF := L.chiSlice.map (QuotientAddGroup.mk' L.dualLattice)

theorem mk_mem_chiTorus_iff {ν : L.aMDual} :
    (QuotientAddGroup.mk ν : L.iaMF) ∈ L.chiTorus ↔ ν ∈ L.chiSlice := by
  refine ⟨?_, fun h => ⟨ν, h, rfl⟩⟩
  rintro ⟨ν', h, h1⟩
  have h2 := L.chiSlice.add_mem h (L.dualLattice_le_chiSlice (QuotientAddGroup.eq.1 h1))
  rwa [add_neg_cancel_left] at h2

theorem mem_chiTorus_iff {q : L.iaMF} : q ∈ L.chiTorus ↔ q.out ∈ L.chiSlice := by
  rw [← L.mk_mem_chiTorus_iff, QuotientAddGroup.out_eq']

theorem isClosed_chiSlice : IsClosed (L.chiSlice : Set L.aMDual) := by
  have h : (L.chiSlice : Set L.aMDual) =
      ⋂ a : ↥d.AG, {ν | Circle.exp (L.dualPair ν (L.HM (L.ofAG a))) = 1} := by
    ext ν
    simp only [SetLike.mem_coe, L.mem_chiSlice_iff, unitaryUnramChar_apply, Set.mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun a =>
    isClosed_eq (Circle.exp.continuous.comp (L.continuous_dualPair_left _)) continuous_const

instance compactSpace_chiTorus : CompactSpace ↥L.chiTorus := by
  refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
  rw [← (QuotientAddGroup.isQuotientMap_mk L.dualLattice).isCoinducing.isClosed_preimage]
  have h : QuotientAddGroup.mk ⁻¹' (L.chiTorus : Set L.iaMF) = (L.chiSlice : Set L.aMDual) :=
    Set.ext fun _ => L.mk_mem_chiTorus_iff
  exact h ▸ L.isClosed_chiSlice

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
  refine L.centralLattice.discreteTopology_of_forall_mem_zmultiples (c := 2 * π)
    (fun H : B => AddMonoidHom.mk' (fun ν => L.dualPair ν H) fun ν ν' => L.dualPair_add_left ν ν' H)
    (fun H => L.continuous_dualPair_left H) (fun H l hl => ?_) fun l hl h => ?_
  · obtain ⟨m, hm⟩ := hBsub H.2
    have h : L.unitaryUnramChar l m.1 = 1 := hl.1 ⟨m.1, m.2⟩
    rw [unitaryUnramChar_apply, Circle.exp_eq_one] at h
    obtain ⟨n, hn⟩ := h
    exact ⟨n, by show n • (2 * π) = L.dualPair l H; rw [← hm, zsmul_eq_mul]; exact hn.symm⟩
  · have hle : L.aG ≤ LinearMap.ker (L.dualPairₗ l) := by
      rw [aG, ← hBspan, Submodule.span_le]
      exact fun H hH => h ⟨H, hH⟩
    funext c
    by_cases hc : L.IsCentralCoord c
    · exact L.mem_aMGDual_iff.1 (fun H hH => LinearMap.mem_ker.1 (hle hH)) c hc
    · exact hl.2 c hc

/-- The pairing with a central `β` only involves the central coordinates. -/
theorem dualPair_congr_of_central {β : L.aMDual} (hβ : ∀ c, ¬ L.IsCentralCoord c → β c = 0)
    {H H' : L.aM} (h : ∀ c, L.IsCentralCoord c → H c = H' c) :
    L.dualPair β H = L.dualPair β H' := Finset.sum_congr rfl fun c _ => by
  by_cases hc : L.IsCentralCoord c
  · rw [h c hc]
  · rw [hβ c hc, zero_mul, zero_mul]

section Continuity

variable {X : Type*} [TopologicalSpace X] {Ψ : L.aMDual → X}

/-- A function that is continuous along the translates `ν + (a_M^G)^*`, `ν ∈ L.chiSlice`, is
continuous on the slice: the slice is a discrete union of such translates. -/
theorem continuousOn_chiSlice
    (h : ∀ ν ∈ L.chiSlice, Continuous fun x : ↥L.aMGDual => Ψ (ν + x)) :
    ContinuousOn Ψ L.chiSlice := by
  intro ν hν
  have hcp : Continuous L.centralPart := L.centralPart.continuous_of_finiteDimensional
  let p : ↥L.chiSlice → ↥L.centralLattice := fun ν' =>
    ⟨L.centralPart ν', L.centralPart_mem_centralLattice ν'.2⟩
  have hp : Continuous p := (hcp.comp continuous_subtypeVal).subtype_mk _
  let y : ↥L.chiSlice → ↥L.aMGDual := fun ν' =>
    ⟨(ν' - ν) - L.centralPart (ν' - ν), L.sub_centralPart_mem _⟩
  have hsub : Continuous fun ν' : ↥L.chiSlice => (ν' : L.aMDual) - ν :=
    continuous_subtypeVal.sub continuous_const
  have hy : Continuous y := (hsub.sub (hcp.comp hsub)).subtype_mk _
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ hν]
  refine ((h ν hν).comp hy).continuousAt.congr ?_
  have h2 : ∀ᶠ ν' in 𝓝 (⟨ν, hν⟩ : ↥L.chiSlice), p ν' = p ⟨ν, hν⟩ :=
    hp.continuousAt.eventually ((isOpen_discrete {p ⟨ν, hν⟩}).mem_nhds rfl)
  filter_upwards [h2] with ν' h3
  have h4 : L.centralPart ν' = L.centralPart ν := congrArg Subtype.val h3
  change Ψ (ν + ((ν' : L.aMDual) - ν - L.centralPart (ν' - ν))) = Ψ ν'
  rw [map_sub, h4, sub_self, sub_zero, add_sub_cancel]

/-- A function on the slice that is continuous and invariant under `𝒜^∨_{M,F}` defines a continuous
function on `L.chiTorus`. -/
theorem continuous_chiTorus_out (hΨ : ContinuousOn Ψ L.chiSlice)
    (hper : ∀ ν ∈ L.chiSlice, ∀ γ ∈ L.dualLattice, Ψ (ν + γ) = Ψ ν) :
    Continuous fun q : ↥L.chiTorus => Ψ (q : L.iaMF).out := by
  have hq : IsOpenQuotientMap ((L.chiTorus : Set L.iaMF).restrictPreimage
      (QuotientAddGroup.mk : L.aMDual → L.iaMF)) :=
    QuotientAddGroup.isOpenQuotientMap_mk.restrictPreimage _
  refine hq.isQuotientMap.continuous_iff.2 ?_
  have hmem (ν : (QuotientAddGroup.mk : L.aMDual → L.iaMF) ⁻¹' (L.chiTorus : Set L.iaMF)) :
      (ν : L.aMDual) ∈ L.chiSlice := L.mk_mem_chiTorus_iff.1 ν.2
  refine (hΨ.comp_continuous continuous_subtypeVal hmem).congr fun ν => ?_
  obtain ⟨γ, hγ⟩ := QuotientAddGroup.mk_out_eq_add L.dualLattice (ν : L.aMDual)
  change Ψ ν = Ψ (QuotientAddGroup.mk (ν : L.aMDual) : L.iaMF).out
  rw [hγ, hper ν (hmem ν) γ γ.2]

end Continuity

end ReducedLeviDatum

namespace ParIndData

variable (D : d.ParIndData) (L : d.ReducedLeviDatum) (hL : d.IsLevi D.FW D.FV L.M)

/-! ## 3. The representations `π_ν` on the space of `π_0` -/

/-- **`π_ν` in the compact picture**: the operator `twistEquiv(ν)⁻¹ π_ν(g) twistEquiv(ν)` on the
space of `i_P^G(σ)`.  On continuous functions it is
`f ↦ (x ↦ e^{i⟨ν, H_P(x g) − H_P(x)⟩} f(x g))` (`compactRho_coe`, `toFun_compactPre`). -/
def compactRho (ν : L.aMDual) (g : ↥d.G) : (d.parInd D).H →L[ℂ] (d.parInd D).H :=
  (D.twistEquiv L hL ν).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (d.parInd (D.unramTwist L hL ν)).ρ g ∘L
      (D.twistEquiv L hL ν).toContinuousLinearEquiv.toContinuousLinearMap

theorem compactRho_apply (ν : L.aMDual) (g : ↥d.G) (v : (d.parInd D).H) :
    D.compactRho L hL ν g v = (D.twistEquiv L hL ν).symm
      ((d.parInd (D.unramTwist L hL ν)).ρ g (D.twistEquiv L hL ν v)) := rfl

theorem twistEquiv_compactRho (ν : L.aMDual) (g : ↥d.G) (v : (d.parInd D).H) :
    D.twistEquiv L hL ν (D.compactRho L hL ν g v) =
      (d.parInd (D.unramTwist L hL ν)).ρ g (D.twistEquiv L hL ν v) :=
  (D.twistEquiv L hL ν).apply_symm_apply _

/-- In the compact picture `S ↦ S π_ν(g)` is `S ↦ S ∘ compactRho ν g`. -/
theorem twistConj_comp_compactRho (ν : L.aMDual) (S : (d.parInd D).H →L[ℂ] (d.parInd D).H)
    (g : ↥d.G) : D.twistConj L hL ν (S ∘L D.compactRho L hL ν g) =
      D.twistConj L hL ν S ∘L (d.parInd (D.unramTwist L hL ν)).ρ g := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := (D.twistEquiv L hL ν).surjective v
  rw [ContinuousLinearMap.comp_apply, ← D.twistEquiv_compactRho L hL ν g v, twistConj_apply,
    twistConj_apply, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- `compactRho` on continuous induced functions. -/
def compactPre (ν : L.aMDual) (g : ↥d.G) (f : D.Pre) : D.Pre :=
  (D.twistPre L hL ν).symm ((D.unramTwist L hL ν).rightTransLin g (D.twistPre L hL ν f))

theorem compactRho_coe (ν : L.aMDual) (g : ↥d.G) (f : D.Pre) :
    D.compactRho L hL ν g (f : D.Hil) = (D.compactPre L hL ν g f : D.Hil) := by
  change (D.twistEquiv L hL ν).symm ((D.unramTwist L hL ν).rho g
    (D.twistEquiv L hL ν (f : D.Hil))) = _
  rw [twistEquiv_coe, rho_coe, twistEquiv_symm_coe]
  rfl

theorem toFun_compactPre (ν : L.aMDual) (g : ↥d.G) (f : D.Pre) (x : ↥d.G) :
    D.toFun (D.compactPre L hL ν g f) x =
      (D.twistFun L hL ν x)⁻¹ • D.twistFun L hL ν (x * g) • D.toFun f (x * g) := rfl

/-- `e^{i⟨ν + ν', H_P⟩} = e^{i⟨ν, H_P⟩} e^{i⟨ν', H_P⟩}`. -/
theorem twistFun_add (ν ν' : L.aMDual) (g : ↥d.G) :
    D.twistFun L hL (ν + ν') g = D.twistFun L hL ν g * D.twistFun L hL ν' g := by
  rw [twistFun, L.dualPair_add_left, Circle.exp_add]; rfl

theorem compactRho_zero (g : ↥d.G) : D.compactRho L hL 0 g = (d.parInd D).ρ g := by
  refine D.rho_ext fun f => ?_
  refine (D.compactRho_coe L hL 0 g f).trans (Eq.trans ?_ (D.rho_coe g f).symm)
  refine congrArg _ (Subtype.ext (funext fun x => ?_))
  change (D.twistFun L hL 0 x)⁻¹ • D.twistFun L hL 0 (x * g) • D.toFun f (x * g) =
    D.toFun f (x * g)
  rw [twistFun_zero, twistFun_zero, inv_one]
  exact (one_smul Circle _).trans (one_smul Circle _)

/-- **Twisting by `β`**: if `e^{i⟨β, H_P(x g)⟩} = z e^{i⟨β, H_P(x)⟩}` for all `x`, then
`π_{ν+β}(g) = z π_ν(g)` in the compact picture. -/
theorem compactRho_add {β : L.aMDual} {g : ↥d.G} {z : Circle}
    (h : ∀ x, D.twistFun L hL β (x * g) = z * D.twistFun L hL β x) (ν : L.aMDual) :
    D.compactRho L hL (ν + β) g = (z : ℂ) • D.compactRho L hL ν g := by
  refine D.rho_ext fun f => ?_
  refine (D.compactRho_coe L hL (ν + β) g f).trans (Eq.trans ?_
    (congrArg ((z : ℂ) • ·) (D.compactRho_coe L hL ν g f)).symm)
  refine Eq.trans (congrArg _ (Subtype.ext (funext fun x => ?_)))
    (UniformSpace.Completion.coe_smul (z : ℂ) (D.compactPre L hL ν g f))
  change (D.twistFun L hL (ν + β) x)⁻¹ • D.twistFun L hL (ν + β) (x * g) • D.toFun f (x * g) =
    z • (D.twistFun L hL ν x)⁻¹ • D.twistFun L hL ν (x * g) • D.toFun f (x * g)
  rw [twistFun_add, twistFun_add, h, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [mul_inv]
  calc _ = (D.twistFun L hL β x)⁻¹ * D.twistFun L hL β x *
        (z * (D.twistFun L hL ν x)⁻¹ * D.twistFun L hL ν (x * g)) := by
          simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = _ := by rw [inv_mul_cancel, one_mul]

/-- For central `β`, **`e^{i⟨β, H_P(·)⟩}` is a character of `G(F)`**. -/
theorem twistFun_mul_of_central {β : L.aMDual} (hβ : ∀ c, ¬ L.IsCentralCoord c → β c = 0)
    (x g : ↥d.G) :
    D.twistFun L hL β (x * g) = D.twistFun L hL β g * D.twistFun L hL β x := by
  rw [twistFun, twistFun, twistFun, ← Circle.exp_add, ← L.dualPair_add_right]
  refine congrArg _ (L.dualPair_congr_of_central hβ fun c hc => ?_)
  rw [L.hP_mul_apply hL D.isCompact_K D.mul_eq hc, Pi.add_apply, add_comm]

/-- For central `β`, `e^{i⟨β, H_P(·)⟩} = 1` on compact subgroups. -/
theorem twistFun_of_central_of_mem {β : L.aMDual} (hβ : ∀ c, ¬ L.IsCentralCoord c → β c = 0)
    {K' : Subgroup ↥d.G} (hK' : IsCompact (K' : Set ↥d.G)) {k : ↥d.G} (hk : k ∈ K') :
    D.twistFun L hL β k = 1 := by
  rw [twistFun, L.dualPair_congr_of_central (H' := 0) hβ fun c hc =>
    L.hP_apply_eq_zero hL D.isCompact_K D.mul_eq hc hK' hk, L.dualPair_zero_right, Circle.exp_zero]

/-- `e^{i⟨ν, H_P(x a)⟩} = e^{i⟨ν, H_M(a)⟩} e^{i⟨ν, H_P(x)⟩}` for `a ∈ A_G(F)`. -/
theorem twistFun_mul_AG (ν : L.aMDual) (x : ↥d.G) (a : ↥d.AG) :
    D.twistFun L hL ν (x * a) = L.unitaryUnramChar ν (L.ofAG a) * D.twistFun L hL ν x := by
  rw [Subgroup.mem_center_iff.1 (d.AG_le_center a.2) x]
  have h := D.twistFun_mul L hL ν ⟨a, hL.le (L.AG_le_M a.2)⟩ x
  rwa [hL.proj_coe (L.ofAG a)] at h

/-- A central element `a` of `G` acts on the values of an induced function by `σ(a)`. -/
theorem toFun_mul_of_mem_center (f : D.Pre) (x : ↥d.G) {a : ↥d.G} (ha : a ∈ Subgroup.center ↥d.G)
    (haP : a ∈ D.P) :
    D.toFun f (x * a) = D.σ.ρ (QuotientGroup.mk ⟨a, haP⟩) (D.toFun f x) :=
  UnitaryInd.toFun_mul_of_mem_center D.toIwasawaDecomp D.sigmaP f x ha haP

variable {D L hL} {χ : ↥d.AG → ℂ}

/-- If the inducing representation `D.σ` acts on `A_G(F)` by `χ`, then `i_P^G(σ)` has central
character `χ` on `A_G(F)`. -/
theorem hasCentralChar_parInd_of_sigma
    (hχ : ∀ a : ↥d.AG, D.σ.ρ (QuotientGroup.mk
      (⟨(a : ↥d.G), d.AG_le_whittB D.FW D.FV a.property⟩ : ↥D.P)) = χ a • 1) :
    HasCentralChar (d.parInd D) d.AG χ := fun a =>
  unitaryInd_rho_eq_smul_of_mem_center D.toIwasawaDecomp D.sigmaP (d.AG_le_center a.2)
    (d.AG_le_whittB _ _ a.2) (hχ a)

theorem compactRho_AG (hχ : HasCentralChar (d.parInd D) d.AG χ) (ν : L.aMDual) (a : ↥d.AG) :
    D.compactRho L hL ν a =
      ((L.unitaryUnramChar ν (L.ofAG a) : ℂ) * χ a) • (1 : (d.parInd D).H →L[ℂ] _) := by
  have h := D.compactRho_add L hL (fun x => D.twistFun_mul_AG L hL ν x a) 0
  rw [zero_add, compactRho_zero, hχ a, smul_smul] at h
  exact h

/-- **The central character of `π_ν`** on `A_G(F)` is `a ↦ χ(a) e^{i⟨ν, H_M(a)⟩}`. -/
theorem hasCentralChar_unramTwist (hχ : HasCentralChar (d.parInd D) d.AG χ) (ν : L.aMDual) :
    HasCentralChar (d.parInd (D.unramTwist L hL ν)) d.AG
      fun a => (L.unitaryUnramChar ν (L.ofAG a) : ℂ) * χ a := by
  intro a
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := (D.twistEquiv L hL ν).surjective v
  rw [← twistEquiv_compactRho, compactRho_AG hχ]
  exact map_smul (D.twistEquiv L hL ν) _ v

/-- For `ν` in the slice, `π_ν` has the same central character as `π_0`. -/
theorem hasCentralChar_of_mem_chiSlice (hχ : HasCentralChar (d.parInd D) d.AG χ) {ν : L.aMDual}
    (hν : ν ∈ L.chiSlice) : HasCentralChar (d.parInd (D.unramTwist L hL ν)) d.AG χ := by
  intro a
  have h : ((L.unitaryUnramChar ν (L.ofAG a) : Circle) : ℂ) * χ a = χ a := by
    rw [hν a, Circle.coe_one, one_mul]
  exact (hasCentralChar_unramTwist hχ ν a).trans (congrArg (· • _) h)

/-! ## 4. Sections over a set of twists -/

variable (D L hL)

/-- **`T` is invariant under the intertwining operators between the `π_ν`, `ν ∈ S`.**  For `S` all
of `a*_M` this is `IsIntertwiningInvariant` (`isIntertwiningInvariantOn_univ`). -/
def IsIntertwiningInvariantOn (S : Set L.aMDual)
    (T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H) : Prop :=
  ∀ ν ∈ S, ∀ ν' ∈ S, ∀ A : (d.parInd (D.unramTwist L hL ν)).H →L[ℂ]
      (d.parInd (D.unramTwist L hL ν')).H,
    (∀ g v, A ((d.parInd (D.unramTwist L hL ν)).ρ g v) =
      (d.parInd (D.unramTwist L hL ν')).ρ g (A v)) →
    A ∘L D.twistConj L hL ν (T ν) = D.twistConj L hL ν' (T ν') ∘L A

/-- **`T_ν` is bi-invariant under `K'`** for every `ν ∈ S`. -/
def IsBiInvariantSectionOn (S : Set L.aMDual) (K' : Subgroup ↥d.G)
    (T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H) : Prop :=
  ∀ ν ∈ S, ∀ k ∈ K',
    (d.parInd (D.unramTwist L hL ν)).ρ k ∘L D.twistConj L hL ν (T ν) = D.twistConj L hL ν (T ν) ∧
    D.twistConj L hL ν (T ν) ∘L (d.parInd (D.unramTwist L hL ν)).ρ k = D.twistConj L hL ν (T ν)

variable {D L hL} {T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H} {S : Set L.aMDual}

theorem isIntertwiningInvariantOn_univ :
    D.IsIntertwiningInvariantOn L hL Set.univ T ↔ D.IsIntertwiningInvariant L hL T :=
  ⟨fun h ν ν' => h ν trivial ν' trivial, fun h ν _ ν' _ => h ν ν'⟩

theorem isBiInvariantSectionOn_univ {K' : Subgroup ↥d.G} :
    D.IsBiInvariantSectionOn L hL Set.univ K' T ↔ D.IsBiInvariantSection L hL K' T :=
  ⟨fun h ν => h ν trivial, fun h ν _ => h ν⟩

theorem IsIntertwiningInvariantOn.mono {S' : Set L.aMDual} (hS : S' ⊆ S)
    (h : D.IsIntertwiningInvariantOn L hL S T) : D.IsIntertwiningInvariantOn L hL S' T :=
  fun ν hν ν' hν' => h ν (hS hν) ν' (hS hν')

theorem IsBiInvariantSectionOn.mono {S' : Set L.aMDual} (hS : S' ⊆ S) {K' : Subgroup ↥d.G}
    (h : D.IsBiInvariantSectionOn L hL S K' T) : D.IsBiInvariantSectionOn L hL S' K' T :=
  fun ν hν => h ν (hS hν)

/-- Multiplying a `K'`-bi-invariant section on `S` by any scalar function `c : L.aMDual → ℂ`
preserves `K'`-bi-invariance on `S`. -/
theorem IsBiInvariantSectionOn.smul {K' : Subgroup ↥d.G} (c : L.aMDual → ℂ)
    (h : D.IsBiInvariantSectionOn L hL S K' T) :
    D.IsBiInvariantSectionOn L hL S K' fun ν => c ν • T ν := fun ν hν k hk => by
  obtain ⟨h1, h2⟩ := h ν hν k hk
  rw [D.twistConj_smul L hL, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, h1, h2]
  exact ⟨rfl, rfl⟩

/-- A finite sum of `K'`-bi-invariant sections on `S` is `K'`-bi-invariant on `S`. -/
theorem IsBiInvariantSectionOn.sum {K' : Subgroup ↥d.G} {ι : Type*} (s : Finset ι)
    {T : ι → L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (h : ∀ i ∈ s, D.IsBiInvariantSectionOn L hL S K' (T i)) :
    D.IsBiInvariantSectionOn L hL S K' fun ν => ∑ i ∈ s, T i ν := fun ν hν k hk => by
  rw [D.twistConj_sum L hL]
  constructor <;> refine ContinuousLinearMap.ext fun v => ?_
  · change (d.parInd (D.unramTwist L hL ν)).ρ k
        ((ContinuousLinearMap.apply ℂ _ v) (∑ i ∈ s, D.twistConj L hL ν (T i ν))) =
      (ContinuousLinearMap.apply ℂ _ v) (∑ i ∈ s, D.twistConj L hL ν (T i ν))
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i hi => DFunLike.congr_fun (h i hi ν hν k hk).1 v
  · change (ContinuousLinearMap.apply ℂ _ ((d.parInd (D.unramTwist L hL ν)).ρ k v))
        (∑ i ∈ s, D.twistConj L hL ν (T i ν)) =
      (ContinuousLinearMap.apply ℂ _ v) (∑ i ∈ s, D.twistConj L hL ν (T i ν))
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i hi => DFunLike.congr_fun (h i hi ν hν k hk).2 v

/-- Multiplying an intertwining-invariant section on `S` by a scalar function `c : L.aMDual → ℂ`
that takes the same value at any two twists `ν, ν' ∈ S` linked by a nonzero `G`-intertwiner
`π_ν → π_{ν'}` preserves intertwining invariance on `S`. -/
theorem IsIntertwiningInvariantOn.smul (c : L.aMDual → ℂ)
    (hc : ∀ ν ∈ S, ∀ ν' ∈ S,
      (∃ A : (d.parInd (D.unramTwist L hL ν)).H →L[ℂ] (d.parInd (D.unramTwist L hL ν')).H,
        A ≠ 0 ∧ ∀ g v, A ((d.parInd (D.unramTwist L hL ν)).ρ g v) =
          (d.parInd (D.unramTwist L hL ν')).ρ g (A v)) → c ν' = c ν)
    (h : D.IsIntertwiningInvariantOn L hL S T) :
    D.IsIntertwiningInvariantOn L hL S fun ν => c ν • T ν := fun ν hν ν' hν' A hA => by
  rcases eq_or_ne A 0 with rfl | hA0
  · simp
  · rw [D.twistConj_smul L hL, D.twistConj_smul L hL, hc ν hν ν' hν' ⟨A, hA0, hA⟩,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, h ν hν ν' hν' A hA]

/-- A finite sum of intertwining-invariant sections on `S` is intertwining-invariant on `S`. -/
theorem IsIntertwiningInvariantOn.sum {ι : Type*} (s : Finset ι)
    {T : ι → L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}
    (h : ∀ i ∈ s, D.IsIntertwiningInvariantOn L hL S (T i)) :
    D.IsIntertwiningInvariantOn L hL S fun ν => ∑ i ∈ s, T i ν := fun ν hν ν' hν' A hA => by
  rw [D.twistConj_sum L hL, D.twistConj_sum L hL]
  refine ContinuousLinearMap.ext fun v => ?_
  change A ((ContinuousLinearMap.apply ℂ _ v) (∑ i ∈ s, D.twistConj L hL ν (T i ν))) =
    (ContinuousLinearMap.apply ℂ _ (A v)) (∑ i ∈ s, D.twistConj L hL ν' (T i ν'))
  rw [map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i hi => DFunLike.congr_fun (h i hi ν hν ν' hν' A hA) v

/-- An intertwining operator `π_ν → π_{ν'}` in the compact picture. -/
theorem comp_compactRho_of_intertwines {ν ν' : L.aMDual}
    {A : (d.parInd (D.unramTwist L hL ν)).H →L[ℂ] (d.parInd (D.unramTwist L hL ν')).H}
    (hA : ∀ g v, A ((d.parInd (D.unramTwist L hL ν)).ρ g v) =
      (d.parInd (D.unramTwist L hL ν')).ρ g (A v)) (g : ↥d.G) :
    ((D.twistEquiv L hL ν').symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L A ∘L
      (D.twistEquiv L hL ν).toContinuousLinearEquiv.toContinuousLinearMap) ∘L
        D.compactRho L hL ν g = D.compactRho L hL ν' g ∘L
    ((D.twistEquiv L hL ν').symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L A ∘L
      (D.twistEquiv L hL ν).toContinuousLinearEquiv.toContinuousLinearMap) :=
  ContinuousLinearMap.ext fun v => by
    change (D.twistEquiv L hL ν').symm (A (D.twistEquiv L hL ν (D.compactRho L hL ν g v))) =
      (D.twistEquiv L hL ν').symm ((d.parInd (D.unramTwist L hL ν')).ρ g
        (D.twistEquiv L hL ν' ((D.twistEquiv L hL ν').symm (A (D.twistEquiv L hL ν v)))))
    rw [twistEquiv_compactRho, hA, LinearIsometryEquiv.apply_symm_apply]

/-- Invariance under intertwining operators, in the compact picture. -/
theorem isIntertwiningInvariantOn_iff :
    D.IsIntertwiningInvariantOn L hL S T ↔ ∀ ν ∈ S, ∀ ν' ∈ S,
      ∀ B : (d.parInd D).H →L[ℂ] (d.parInd D).H,
        (∀ g, B ∘L D.compactRho L hL ν g = D.compactRho L hL ν' g ∘L B) →
          B ∘L T ν = T ν' ∘L B := by
  constructor
  · intro h ν hν ν' hν' B hB
    have h1 := h ν hν ν' hν'
      ((D.twistEquiv L hL ν').toContinuousLinearEquiv.toContinuousLinearMap ∘L B ∘L
        (D.twistEquiv L hL ν).symm.toContinuousLinearEquiv.toContinuousLinearMap) fun g v => by
      obtain ⟨v, rfl⟩ := (D.twistEquiv L hL ν).surjective v
      have h2 := congrArg (fun S => D.twistEquiv L hL ν' (S v)) (hB g)
      refine h2.trans ((D.twistEquiv_compactRho L hL ν' g (B v)).trans ?_)
      exact congrArg (fun w => (d.parInd (D.unramTwist L hL ν')).ρ g (D.twistEquiv L hL ν' (B w)))
        ((D.twistEquiv L hL ν).symm_apply_apply v).symm
    refine ContinuousLinearMap.ext fun v => (D.twistEquiv L hL ν').injective ?_
    have h2 := congrArg (fun S => S (D.twistEquiv L hL ν v)) h1
    change D.twistEquiv L hL ν' (B ((D.twistEquiv L hL ν).symm (D.twistEquiv L hL ν
        (T ν ((D.twistEquiv L hL ν).symm (D.twistEquiv L hL ν v)))))) =
      D.twistEquiv L hL ν' (T ν' ((D.twistEquiv L hL ν').symm (D.twistEquiv L hL ν'
        (B ((D.twistEquiv L hL ν).symm (D.twistEquiv L hL ν v)))))) at h2
    simp only [LinearIsometryEquiv.symm_apply_apply] at h2
    exact h2
  · intro h ν hν ν' hν' A hA
    have h1 := h ν hν ν' hν' _ (comp_compactRho_of_intertwines hA)
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨v, rfl⟩ := (D.twistEquiv L hL ν).surjective v
    have h2 := congrArg (fun S => D.twistEquiv L hL ν' (S v)) h1
    change D.twistEquiv L hL ν' ((D.twistEquiv L hL ν').symm (A (D.twistEquiv L hL ν (T ν v)))) =
      _ at h2
    rw [LinearIsometryEquiv.apply_symm_apply] at h2
    refine Eq.trans ?_ h2
    exact congrArg (fun w => A (D.twistEquiv L hL ν (T ν w)))
      ((D.twistEquiv L hL ν).symm_apply_apply v)

/-- Bi-invariance under `K'`, in the compact picture. -/
theorem isBiInvariantSectionOn_iff {K' : Subgroup ↥d.G} :
    D.IsBiInvariantSectionOn L hL S K' T ↔ ∀ ν ∈ S, ∀ k ∈ K',
      D.compactRho L hL ν k ∘L T ν = T ν ∧ T ν ∘L D.compactRho L hL ν k = T ν := by
  refine forall₄_congr fun ν _ k _ => and_congr ?_ ?_
  · constructor <;> intro h <;> refine ContinuousLinearMap.ext fun v => ?_
    · refine (D.twistEquiv L hL ν).injective ((D.twistEquiv_compactRho L hL ν k _).trans ?_)
      have h2 := congrArg (fun S => S (D.twistEquiv L hL ν v)) h
      change (d.parInd (D.unramTwist L hL ν)).ρ k (D.twistEquiv L hL ν (T ν
          ((D.twistEquiv L hL ν).symm (D.twistEquiv L hL ν v)))) = D.twistEquiv L hL ν (T ν
          ((D.twistEquiv L hL ν).symm (D.twistEquiv L hL ν v))) at h2
      rwa [LinearIsometryEquiv.symm_apply_apply] at h2
    · refine (D.twistEquiv_compactRho L hL ν k _).symm.trans ?_
      exact congrArg (fun S => D.twistEquiv L hL ν (S ((D.twistEquiv L hL ν).symm v))) h
  · constructor <;> intro h <;> refine ContinuousLinearMap.ext fun v => ?_
    · refine (D.twistEquiv L hL ν).injective ?_
      have h2 := congrArg (fun S => S (D.twistEquiv L hL ν v)) h
      change _ = D.twistEquiv L hL ν (T ν
          ((D.twistEquiv L hL ν).symm (D.twistEquiv L hL ν v))) at h2
      rwa [LinearIsometryEquiv.symm_apply_apply] at h2
    · obtain ⟨v, rfl⟩ := (D.twistEquiv L hL ν).surjective v
      change D.twistEquiv L hL ν (T ν (D.compactRho L hL ν k v)) =
        D.twistEquiv L hL ν (T ν ((D.twistEquiv L hL ν).symm (D.twistEquiv L hL ν v)))
      rw [LinearIsometryEquiv.symm_apply_apply]
      exact congrArg (fun S => D.twistEquiv L hL ν (S v)) h

/-! ## 5. Extension of a section over the slice -/

variable (L) in
/-- **The extension of a section over the slice to `a*_M`**: for `ν = ν₀ + β`, `β` the central
part, `T̃_ν = ∑_λ c(β − λ) T_{ν₀ + λ}`, over the central `λ` in the slice. -/
def extendSection (c : L.aMDual → ℝ) (T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H)
    (ν : L.aMDual) : (d.parInd D).H →L[ℂ] (d.parInd D).H :=
  ∑ᶠ l : ↥L.centralLattice, (c (L.centralPart ν - l) : ℂ) • T (ν - L.centralPart ν + l)

variable {c : L.aMDual → ℝ}

theorem sub_centralPart_add_mem (ν : L.aMDual) (l : ↥L.centralLattice) :
    ν - L.centralPart ν + l ∈ L.chiSlice :=
  L.chiSlice.add_mem (L.aMGDual_le_chiSlice (L.sub_centralPart_mem ν)) l.2.1

private theorem locallyFinite_extendSection (hc : HasCompactSupport c) :
    LocallyFinite fun l : ↥L.centralLattice => Function.support fun ν : L.aMDual =>
      (c (L.centralPart ν - l) : ℂ) • T (ν - L.centralPart ν + l) :=
  (L.centralLattice.locallyFinite_support_sub hc
    L.centralPart.continuous_of_finiteDimensional).subset fun l ν hν h0 =>
    hν (by simp only at h0 ⊢; rw [h0, Complex.ofReal_zero, zero_smul])

private theorem finite_support_extendSection (hc : HasCompactSupport c) (ν : L.aMDual) :
    (Function.support fun l : ↥L.centralLattice =>
      (c (L.centralPart ν - l) : ℂ) • T (ν - L.centralPart ν + l)).Finite :=
  (locallyFinite_extendSection (T := T) hc).point_finite ν

/-- `T̃` is smooth if `T` is smooth on the translates of `(a_M^G)^*` in the slice. -/
theorem contDiff_extendSection (hc : ContDiff ℝ ∞ c) (hcs : HasCompactSupport c)
    (hT : ∀ ν ∈ L.chiSlice, ContDiff ℝ ∞ fun x : ↥L.aMGDual => T (ν + x)) :
    ContDiff ℝ ∞ (D.extendSection L c T) := by
  have hP : ContDiff ℝ ∞ L.centralPart := (LinearMap.toContinuousLinearMap L.centralPart).contDiff
  -- the projection to `(a_M^G)^*`
  let q : L.aMDual →ₗ[ℝ] ↥L.aMGDual :=
    (LinearMap.id - L.centralPart).codRestrict L.aMGDual L.sub_centralPart_mem
  have hq : ContDiff ℝ ∞ q := (LinearMap.toContinuousLinearMap q).contDiff
  have hterm (l : ↥L.centralLattice) : ContDiff ℝ ∞ fun ν : L.aMDual =>
      (c (L.centralPart ν - l) : ℂ) • T (ν - L.centralPart ν + l) := by
    refine ContDiff.smul (Complex.ofRealCLM.contDiff.comp (hc.comp (hP.sub contDiff_const))) ?_
    have h : (fun ν : L.aMDual => T (ν - L.centralPart ν + l)) =
        (fun x : ↥L.aMGDual => T (l + x)) ∘ q := funext fun ν => congrArg T (add_comm _ _)
    rw [h]
    exact (hT l l.2.1).comp hq
  refine contDiff_iff_contDiffAt.2 fun ν => ?_
  obtain ⟨s, hs⟩ := finsum_eventually_eq_sum (locallyFinite_extendSection (T := T) hcs) ν
  exact (ContDiff.sum fun l _ => hterm l).contDiffAt.congr_of_eventuallyEq hs

/-- `T̃ = T` on the slice, if `c` is `1` at `0` and `0` at the other points of the lattice. -/
theorem extendSection_eq (hc1 : c 0 = 1) (hc0 : ∀ l ∈ L.centralLattice, l ≠ 0 → c l = 0)
    {ν : L.aMDual} (hν : ν ∈ L.chiSlice) : D.extendSection L c T ν = T ν := by
  let l₀ : ↥L.centralLattice := ⟨_, L.centralPart_mem_centralLattice hν⟩
  rw [extendSection, finsum_eq_single _ l₀ fun l hl => ?_]
  · rw [show (l₀ : L.aMDual) = L.centralPart ν from rfl, sub_self, hc1, Complex.ofReal_one,
      one_smul, sub_add_cancel]
  · rw [hc0 _ (L.centralLattice.sub_mem l₀.2 l.2) fun h => hl (Subtype.ext (sub_eq_zero.1 h).symm),
      Complex.ofReal_zero, zero_smul]

private theorem comp_extendSection (hc : HasCompactSupport c)
    (B : (d.parInd D).H →L[ℂ] (d.parInd D).H) (ν : L.aMDual) :
    B ∘L D.extendSection L c T ν = ∑ᶠ l : ↥L.centralLattice,
      (c (L.centralPart ν - l) : ℂ) • (B ∘L T (ν - L.centralPart ν + l)) :=
  (AddMonoidHom.map_finsum (ContinuousLinearMap.compL ℂ _ _ _ B).toLinearMap.toAddMonoidHom
    (finite_support_extendSection hc ν)).trans
      (finsum_congr fun _ => ContinuousLinearMap.comp_smul _ _ _)

private theorem extendSection_comp (hc : HasCompactSupport c)
    (B : (d.parInd D).H →L[ℂ] (d.parInd D).H) (ν : L.aMDual) :
    D.extendSection L c T ν ∘L B = ∑ᶠ l : ↥L.centralLattice,
      (c (L.centralPart ν - l) : ℂ) • (T (ν - L.centralPart ν + l) ∘L B) :=
  (AddMonoidHom.map_finsum ((ContinuousLinearMap.compL ℂ (d.parInd D).H (d.parInd D).H
    (d.parInd D).H).flip B).toLinearMap.toAddMonoidHom (finite_support_extendSection hc ν)).trans
      (finsum_congr fun _ => ContinuousLinearMap.smul_comp _ _ _)

/-- `π_{ν₀+λ}(g) = z π_ν(g)` in the compact picture, with `z` the value at `g` of the character
attached to the central element `λ − β`. -/
private theorem compactRho_sub_centralPart (ν l : L.aMDual)
    (hl : ∀ c, ¬ L.IsCentralCoord c → l c = 0) (g : ↥d.G) :
    D.compactRho L hL (ν - L.centralPart ν + l) g =
      (D.twistFun L hL (l - L.centralPart ν) g : ℂ) • D.compactRho L hL ν g := by
  have h : ν - L.centralPart ν + l = ν + (l - L.centralPart ν) := by abel
  have h1 : ∀ c, ¬ L.IsCentralCoord c → (l - L.centralPart ν) c = 0 := fun c hc => by
    rw [Pi.sub_apply, hl c hc, L.centralPart_apply_of_not hc, sub_zero]
  rw [h]
  exact D.compactRho_add L hL (fun x => D.twistFun_mul_of_central L hL h1 x g) ν

/-- `T̃` is bi-invariant under a compact subgroup `K'` if `T` is. -/
theorem isBiInvariantSection_extendSection (hc : HasCompactSupport c) {K' : Subgroup ↥d.G}
    (hK' : IsCompact (K' : Set ↥d.G)) (hT : D.IsBiInvariantSectionOn L hL L.chiSlice K' T) :
    D.IsBiInvariantSection L hL K' (D.extendSection L c T) := by
  rw [← isBiInvariantSectionOn_univ, isBiInvariantSectionOn_iff]
  rw [isBiInvariantSectionOn_iff] at hT
  intro ν _ k hk
  have h (l : ↥L.centralLattice) :
      D.compactRho L hL (ν - L.centralPart ν + l) k = D.compactRho L hL ν k := by
    rw [compactRho_sub_centralPart ν l l.2.2, D.twistFun_of_central_of_mem L hL (fun c hc => by
      rw [Pi.sub_apply, l.2.2 c hc, L.centralPart_apply_of_not hc, sub_zero]) hK' hk,
      Circle.coe_one, one_smul]
  constructor
  · rw [comp_extendSection hc]
    refine finsum_congr fun l => ?_
    rw [← h l, (hT _ (sub_centralPart_add_mem ν l) k hk).1]
  · rw [extendSection_comp hc]
    refine finsum_congr fun l => ?_
    rw [← h l, (hT _ (sub_centralPart_add_mem ν l) k hk).2]

/-- A nonzero intertwining operator `π_ν → π_{ν'}` exists only if `ν − ν'` is in the slice: compare
the central characters. -/
theorem sub_mem_chiSlice_of_intertwining (hχ : HasCentralChar (d.parInd D) d.AG χ)
    {ν ν' : L.aMDual} {B : (d.parInd D).H →L[ℂ] (d.parInd D).H} (hB0 : B ≠ 0)
    (hB : ∀ g, B ∘L D.compactRho L hL ν g = D.compactRho L hL ν' g ∘L B) :
    ν - ν' ∈ L.chiSlice := by
  obtain ⟨v, hv⟩ : ∃ v, B v ≠ 0 := by
    by_contra! h
    exact hB0 (ContinuousLinearMap.ext h)
  intro a
  -- `χ a ≠ 0`, since `π_0(a)` is invertible
  have hχa : χ a ≠ 0 := by
    intro h0
    have h1 : (d.parInd D).ρ a (B v) = χ a • B v := congrArg (fun S => S (B v)) (hχ a)
    have h2 : ‖(d.parInd D).ρ a (B v)‖ = ‖B v‖ := (d.parInd D).isUnitary.norm_map _ _
    rw [h1, h0, zero_smul, norm_zero] at h2
    exact hv (norm_eq_zero.1 h2.symm)
  have h := congrArg (fun S => S v) (hB a)
  rw [compactRho_AG hχ, compactRho_AG hχ] at h
  have h1 : ((L.unitaryUnramChar ν (L.ofAG a) : ℂ) * χ a) • B v =
      ((L.unitaryUnramChar ν' (L.ofAG a) : ℂ) * χ a) • B v := (map_smul B _ v).symm.trans h
  have h2 : L.unitaryUnramChar ν (L.ofAG a) = L.unitaryUnramChar ν' (L.ofAG a) :=
    Circle.ext (mul_right_cancel₀ hχa (smul_left_injective ℂ hv h1))
  rw [L.unitaryUnramChar_apply, L.unitaryUnramChar_apply] at h2
  rw [L.unitaryUnramChar_apply, L.dualPair_sub_left, Circle.exp_sub, h2, div_self']

/-- `T̃` is invariant under intertwining operators if `T` is. -/
theorem isIntertwiningInvariant_extendSection (hχ : HasCentralChar (d.parInd D) d.AG χ)
    (hc : HasCompactSupport c) (hT : D.IsIntertwiningInvariantOn L hL L.chiSlice T) :
    D.IsIntertwiningInvariant L hL (D.extendSection L c T) := by
  rw [← isIntertwiningInvariantOn_univ, isIntertwiningInvariantOn_iff]
  rw [isIntertwiningInvariantOn_iff] at hT
  intro ν _ ν' _ B hB
  by_cases hB0 : B = 0
  · subst hB0; rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  let δ : ↥L.centralLattice := ⟨L.centralPart (ν - ν'),
    L.centralPart_mem_centralLattice (sub_mem_chiSlice_of_intertwining hχ hB0 hB)⟩
  have hδ : (δ : L.aMDual) = L.centralPart ν - L.centralPart ν' := map_sub _ _ _
  rw [comp_extendSection hc, extendSection_comp hc]
  refine Eq.trans ?_ (finsum_comp_equiv (Equiv.subRight δ))
  refine finsum_congr fun l => ?_
  have h1 : ((Equiv.subRight δ l : ↥L.centralLattice) : L.aMDual) = l - δ := rfl
  have h2 : L.centralPart ν' - (l - δ) = L.centralPart ν - l := by rw [hδ]; abel
  rw [h1, h2]
  refine congrArg _ (hT _ (sub_centralPart_add_mem ν l) _
    (sub_centralPart_add_mem ν' (l - δ)) B fun g => ?_)
  have h3 : (l : L.aMDual) - δ - L.centralPart ν' = l - L.centralPart ν := by rw [hδ]; abel
  rw [compactRho_sub_centralPart ν l l.2.2,
    compactRho_sub_centralPart ν' _ (l - δ).2.2, AddSubgroup.coe_sub, h3,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, hB]

/-- **Extension of a section over the slice**: a section over the `π_ν` with the central character
of `π_0`, smooth, bi-invariant under an open subgroup and invariant under intertwining operators, is
the restriction of such a section over all the `π_ν`. -/
theorem exists_extendSection (hχ : HasCentralChar (d.parInd D) d.AG χ)
    (hT : ∀ ν ∈ L.chiSlice, ContDiff ℝ ∞ fun x : ↥L.aMGDual => T (ν + x))
    (hK : ∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧
      D.IsBiInvariantSectionOn L hL L.chiSlice K' T)
    (hinv : D.IsIntertwiningInvariantOn L hL L.chiSlice T) :
    ∃ T' : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H, ContDiff ℝ ∞ T' ∧
      (∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧ D.IsBiInvariantSection L hL K' T') ∧
      D.IsIntertwiningInvariant L hL T' ∧ ∀ ν ∈ L.chiSlice, T' ν = T ν := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  obtain ⟨K', hK'o, hK'⟩ := hK
  obtain ⟨K₁, hK₁o, hK₁c, hK₁⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥d.G) _
    (hK'o.mem_nhds K'.one_mem)
  obtain ⟨c, hc, hcs, hc1, hc0⟩ := L.centralLattice.exists_contDiff_eq_one_eq_zero
  exact ⟨D.extendSection L c T, contDiff_extendSection hc hcs hT,
    ⟨K₁, hK₁o, isBiInvariantSection_extendSection hcs hK₁c fun ν hν k hk => hK' ν hν k (hK₁ hk)⟩,
    isIntertwiningInvariant_extendSection hχ hcs hinv, fun ν hν => extendSection_eq hc1 hc0 hν⟩

end ParIndData

end GGPData

end GSpinGGP
