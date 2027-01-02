/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.WeightedOrbital
import GSpinGGP.GGP.RegularCentralizer

/-!
# `G_x(F)` for regular semisimple `x`

For `x ∈ G_reg(F)` (semisimple, `𝔤_x` abelian; `regularSet`), the two facts about `G_x(F)` that
the weighted orbital integrals of `TraceFormula/WeightedOrbital.lean` take as hypotheses:

* `commute_of_mem_centG`: `G_x(F)` is commutative (it is the group of `F`-points of a maximal
  torus), so every left Haar measure on it is right invariant
  (`isMulRightInvariant_of_mem_regularSet`), and `G_x(F) ⊆ G_a(F)` for every `a` commuting with
  `x` (`centG_le_centG_of_mem`);
* `centG_le_M`: `G_x(F) ⊆ M(F)` for `x ∈ M(F)` (Waldspurger, Compos. Math. 146 (2010), §2.3:
  `G_x = M_x ⊂ M`; Beuzart-Plessis, Astérisque 418, §1.10).  The sources' `G_x` is the neutral
  component `Z_G(x)⁰`; `centG x` is the full centralizer, which is the same here, since `Z_G(x)` is
  connected (Steinberg; the derived group `Spin × Spin` is simply connected).

For the Lie algebra `𝔤_x(F)`: its elements near `0` are regular semisimple
(`eventually_isRegularSS_of_regular`) and its only nilpotent element is `0`
(`eq_zero_of_isNilpotent_of_regular`).

The first two reduce, factor by factor on `G = GSpin(W) × GSpin(V)`, to `commute_of_isRegular`, and
the second then to `mem_flagLevi_of_commute` (`GGP/RegularCentralizer.lean`).
`weightedOrbitalIntegral_conj_K_of_mem_regularSet` is `weightedOrbitalIntegral_conj_K` for
`x ∈ M(F) ∩ G_reg(F)` with these hypotheses discharged.
-/

noncomputable section

open MeasureTheory Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable {d : GGPData F} {x : ↥d.G}

/-- **`G_x(F)` is commutative for `x ∈ G_reg(F)`**: on each factor `GSpin(W)`, `GSpin(V)` the
components of `x` are regular semisimple (`isLieAbelian_lieCentralizer_fst_snd`), and
`commute_of_isRegular` applies. -/
theorem commute_of_mem_centG (hx : x ∈ regularSet d.G d.lie) {g h : ↥d.G}
    (hg : g ∈ d.centG x) (hh : h ∈ d.centG x) : Commute g h := by
  obtain ⟨hss, hab⟩ := hx
  have hssW := isSS_algHom (AlgHom.fst F _ _) hss
  have hssV := isSS_algHom (AlgHom.snd F _ _) hss
  obtain ⟨habW, habV⟩ := isLieAbelian_lieCentralizer_fst_snd d hab
  have hg' := Subgroup.mem_centralizer_singleton_iff.1 hg
  have hh' := Subgroup.mem_centralizer_singleton_iff.1 hh
  have hW := commute_of_isRegular d.nondeg (d.fst x) hssW habW (hg'.map d.fst) (hh'.map d.fst)
  have hV := commute_of_isRegular d.nondeg_QV (d.snd x) hssV habV (hg'.map d.snd)
    (hh'.map d.snd)
  have hp : Commute (d.fst g, d.snd g) (d.fst h, d.snd h) := Prod.ext hW.eq hV.eq
  simpa only [pair_fst_snd] using hp.map d.pair

/-- **`G_y(F) ⊆ G_a(F)` for `y ∈ G_reg(F)` commuting with `a`**: `G_y(F)` is commutative
(`commute_of_mem_centG`) and contains `a`. -/
theorem centG_le_centG_of_mem {a y : ↥d.G} (hy : y ∈ regularSet d.G d.lie)
    (hya : y ∈ d.centG a) : d.centG y ≤ d.centG a := fun _ hz =>
  Subgroup.mem_centralizer_singleton_iff.2 (commute_of_mem_centG hy hz
    (Subgroup.mem_centralizer_singleton_iff.2 (Subgroup.mem_centralizer_singleton_iff.1 hya).symm))

/-- **Every Haar measure on a subgroup of `G_x(F)` is right invariant, for `x ∈ G_reg(F)`**:
`G_x(F)` is commutative (`commute_of_mem_centG`).  Not an instance, the regularity of `x` being a
hypothesis; consumers use it with `have`. -/
theorem isMulRightInvariant_of_le_centG (hx : x ∈ regularSet d.G d.lie)
    (S : Subgroup ↥(d.centG x)) (μ : Measure ↥S) [μ.IsMulLeftInvariant] :
    μ.IsMulRightInvariant :=
  isMulRightInvariant_of_forall_commute (fun a b => Subtype.ext <| Subtype.ext <| by
    simpa using (commute_of_mem_centG hx (a : ↥(d.centG x)).prop (b : ↥(d.centG x)).prop).eq) μ

/-- **Haar measures on `G_x(F)` are right invariant for `x ∈ G_reg(F)`**
(`commute_of_mem_centG`). -/
theorem isMulRightInvariant_of_mem_regularSet (hx : x ∈ regularSet d.G d.lie)
    (μ : Measure ↥(d.centG x)) [μ.IsMulLeftInvariant] : μ.IsMulRightInvariant :=
  isMulRightInvariant_of_forall_commute
    (fun a b => Subtype.ext (commute_of_mem_centG hx a.prop b.prop).eq) μ

/-- **`G_x(F) ⊆ M(F)` for `x ∈ M(F) ∩ G_reg(F)`** (Waldspurger 2010, §2.3; Beuzart-Plessis
§1.10): factorwise `mem_flagLevi_of_commute_of_isRegular`.  The sources state it for
`G_x = Z_G(x)⁰`; `centG x` is the full centralizer, the same here since `Z_G(x)` is connected
(Steinberg; `Spin` is simply connected). -/
theorem centG_le_M (L : d.FlagLeviDatum) (hx : x ∈ regularSet d.G d.lie) (hxM : x ∈ L.M) :
    d.centG x ≤ L.M := by
  obtain ⟨hss, hab⟩ := hx
  have hssW := isSS_algHom (AlgHom.fst F _ _) hss
  have hssV := isSS_algHom (AlgHom.snd F _ _) hss
  obtain ⟨habW, habV⟩ := isLieAbelian_lieCentralizer_fst_snd d hab
  obtain ⟨hxW, hxV⟩ := hxM
  intro g hg
  have hg' := Subgroup.mem_centralizer_singleton_iff.1 hg
  exact ⟨mem_flagLevi_of_commute_of_isRegular d.nondeg L.hsW hxW hssW habW (hg'.map d.fst),
    mem_flagLevi_of_commute_of_isRegular d.nondeg_QV L.hsV hxV hssV habV (hg'.map d.snd)⟩

/-- **`J_M(x, ·)` is invariant under conjugation by `K`**, for `x ∈ M(F) ∩ G_reg(F)` and any Haar
measure on `G_x(F)`: `weightedOrbitalIntegral_conj_K` with `G_x(F) ⊆ M(F)` (`centG_le_M`) and the
right invariance of the Haar measure (`isMulRightInvariant_of_mem_regularSet`) discharged. -/
theorem weightedOrbitalIntegral_conj_K_of_mem_regularSet {L : d.ReducedLeviDatum}
    {K : d.IwasawaK L.toFlagLeviDatum} (hx : x ∈ regularSet d.G d.lie) (hxM : x ∈ L.M)
    (μ : Measure ↥(d.centG x)) [μ.IsHaarMeasure] {k : ↥d.G} (hk : k ∈ K.K) (f : ↥d.G → ℂ) :
    d.weightedOrbitalIntegral L K x μ (fun g => f (k * g * k⁻¹)) =
      d.weightedOrbitalIntegral L K x μ f := by
  have := isMulRightInvariant_of_mem_regularSet hx μ
  exact weightedOrbitalIntegral_conj_K (centG_le_M L.toFlagLeviDatum hx hxM) μ hk f

/-! ## Nilpotent elements of `𝔤_x(F)` -/

section Nilpotent

local notation "𝔱" => lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)

/-- For `x` regular, `(𝔤_x)_X = 𝔤_x` for `X ∈ 𝔤_x`. -/
theorem lieCentralizer_eq_self_of_regular (hx : x ∈ regularSet d.G d.lie) {X : d.ambient}
    (hX : X ∈ 𝔱) : lieCentralizer 𝔱 X = 𝔱 :=
  le_antisymm inf_le_left fun Y hY => mem_lieCentralizer.2
    ⟨hY, isLieAbelian_iff_forall_commute.1 hx.2 X hX Y hY⟩

/-- For `x` regular, the elements of `𝔤_x(F)` near `0` are regular semisimple in `𝔤_x`. -/
theorem eventually_isRegularSS_of_regular (hx : x ∈ regularSet d.G d.lie) :
    ∀ᶠ Y in 𝓝 (0 : d.ambient), Y ∈ 𝔱 → IsRegularSS 𝔱 Y := by
  have h0 : IsRegularSS 𝔱 (0 : d.ambient) := by
    refine ⟨?_, by rw [lieCentralizer_eq_self_of_regular hx (zero_mem _)]; exact hx.2⟩
    unfold IsSS
    rw [LinearMap.mulLeft_zero_eq_zero]
    exact Module.End.isSemisimple_zero
  obtain ⟨t, ht, he⟩ := isOpen_induced_iff.1 (isOpen_setOf_isRegularSS_lieCentralizer d x hx.1)
  have h0t : (0 : d.ambient) ∈ t := by
    have : (0 : ↥𝔱) ∈ (Subtype.val ⁻¹' t : Set ↥𝔱) := by rw [he]; exact h0
    exact this
  filter_upwards [ht.mem_nhds h0t] with Y hY hYt
  have : (⟨Y, hYt⟩ : ↥𝔱) ∈ (Subtype.val ⁻¹' t : Set ↥𝔱) := hY
  rw [he] at this
  exact this

/-- **For `x` regular, `0` is the only nilpotent element of `𝔤_x(F)`**: a small multiple of a
nilpotent element is semisimple (`eventually_isRegularSS_of_regular`), hence zero. -/
theorem eq_zero_of_isNilpotent_of_regular (hx : x ∈ regularSet d.G d.lie) {N : d.ambient}
    (hN : N ∈ 𝔱) (hn : IsNilpotent N) : N = 0 := by
  have := isTopologicalRing_of_moduleTopology F d.ambient
  have := IsModuleTopology.toContinuousSMul F d.ambient
  have ht : Tendsto (fun c : F => c • N) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun c : F => c • N) (𝓝 0) (𝓝 ((0 : F) • N)) :=
      (continuous_id.smul continuous_const).tendsto _
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨c, hc, hc0⟩ :=
    ((ht.eventually (eventually_isRegularSS_of_regular hx)).and self_mem_nhdsWithin).exists
  have hss : IsSS F (c • N) := (hc ((𝔱).smul_mem c hN)).1
  have hnil : IsNilpotent (LinearMap.mulLeft F (c • N)) := by
    obtain ⟨k, hk⟩ := hn
    exact ⟨k, by rw [LinearMap.pow_mulLeft, smul_pow, hk, smul_zero,
      LinearMap.mulLeft_zero_eq_zero]⟩
  have h := congrArg (fun T : Module.End F d.ambient => T 1)
    (Module.End.eq_zero_of_isNilpotent_isSemisimple hnil hss)
  have h' : c • N = 0 := by simpa using h
  exact (smul_eq_zero.1 h').resolve_left hc0

end Nilpotent

end GGPData

end GSpinGGP
