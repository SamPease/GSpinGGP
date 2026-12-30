/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.ScuspLift
import GSpinGGP.TraceFormula.DiagGoodNbhd
import GSpinGGP.TraceFormula.EllipticCompact
import GSpinGGP.TraceFormula.FlagLevi
import GSpinGGP.TraceFormula.GoodDomainSat
import GSpinGGP.TraceFormula.InducedCharacter

/-!
# `waldspurger2010_lift_ell` at regular elements

The axiom `waldspurger2010_lift_ell` lifts quasi-characters of `𝔤_x(F)` to strongly cuspidal
functions on `G(F)` near an elliptic `x` (Waldspurger 2010, §3.1, Prop. 6.4 and Lemme 6.2).  Here
its whole statement is proved without it when `x` is regular, for every datum, so also when `G` has
proper parabolic subgroups and with `θ' ≠ 0`.

* `waldspurger2010_lift_ell_of_regular`: the statement of the axiom at a regular `x`, for every `y`
  and every quasi-character `θ'`.  It uses the axiom `waldspurger_goodNbhd` for `(ω, Ω)`, and none
  on `θ_f`.  The function `f` is the average over a compact open subgroup in the proof of
  Waldspurger's Lemme 6.2, written out for a torus `G_x`.
* `exists_lift_one_of_regular`: an instance with `θ'(0) = 1`: a strongly cuspidal `f` with
  `θ_f(x) = 1`.

The two facts on elliptic regular elements behind it: they do not lie in proper parabolic subgroups,
and `a_{M(x)} = a_G` for them, so that `v_{M(x)} = 1`.
-/

noncomputable section

open MeasureTheory Topology Filter Module GSpinGGP GSpinGGP.Sanity

namespace GSpinGGP.AxiomRedTeam

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-! ## Elliptic regular elements and parabolic subgroups -/

/-- **Proper parabolic subgroups miss an open and closed conjugation-invariant set of elliptic
regular elements**: `p = m u ∈ Ω` gives `m ∈ Ω` (contract `U`), and no elliptic regular element
lies in a proper Levi subgroup (`relConjClasses_eq_empty_of_mem_ellRegSet`). -/
private theorem notMem_of_mem_whittB {Ω : Set ↥d.G} (ho : IsOpen Ω) (hc : IsClosed Ω)
    (hinv : ∀ y g : ↥d.G, g ∈ Ω → y * g * y⁻¹ ∈ Ω) (hell : Ω ⊆ d.ellRegSet)
    {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV} (hP : d.IsProperFlagPair FW FV)
    {p : ↥d.G} (hp : p ∈ d.whittB FW FV) : p ∉ Ω := by
  intro hpΩ
  obtain ⟨L, rfl, rfl⟩ := d.exists_flagLeviDatum FW FV
  obtain ⟨m, hm, u, hu, rfl⟩ := GGPData.exists_mem_flagLeviG_mul L.hsW L.hsV hp
  obtain ⟨c, hcL⟩ := GGPData.exists_tendsto_conj_whittB d L.FW L.FV
  obtain ⟨l, hl⟩ := hcL m (GGPData.flagLeviG_le_whittB L.hsW L.hsV hm)
  have hiff : ∀ (k : ℕ) (g : ↥d.G), c ^ k * g * (c ^ k)⁻¹ ∈ Ω ↔ g ∈ Ω := fun k g =>
    ⟨fun h => by simpa [mul_assoc] using hinv (c ^ k)⁻¹ _ h, hinv _ g⟩
  have hmΩ : m ∈ Ω := by
    refine (mem_iff_of_tendsto_of_isClopen ho hc hiff (hl u hu) ?_).1 hpΩ
    simpa using hl 1 (one_mem _)
  have h := L.relConjClasses_eq_empty_of_mem_ellRegSet hP (hell hmΩ)
  rw [relConjClasses_eq_empty_iff] at h
  exact h 1 (one_mem _) ⟨m, hm, by simp⟩

/-- The square of an element of `A_M(F)` commutes with `M(F)`. -/
private theorem commute_sq_of_mem_AMF (L : d.ReducedLeviDatum) {a m : ↥d.G} (ha : a ∈ L.AMF)
    (hm : m ∈ L.M) : Commute m (a ^ 2) := by
  have key : ∀ {U : Type _} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
      {Q : QuadraticForm F U} (hQ : IsNondeg Q) {ι : Type} [Fintype ι] {b : Basis ι F U}
      {wt : ι → ℤ} {a m : GSpin Q}, a ∈ wtScalar Q b wt → m ∈ flagLevi (Q := Q) b wt →
      Commute m (a ^ 2) := by
    intro U _ _ _ Q hQ ι _ b wt a m ha hm
    obtain ⟨c, -, hc⟩ := ha
    have hP : Commute (specP Q a) (specP Q m) := LinearEquiv.toLinearMap_injective
      (commute_of_mem_flagLevi hm (E := (specP Q a : U →ₗ[F] U)) (c := fun w => (c w : F)) hc)
    exact (CentralizerSign.signTrivial_sq hQ hP (a ^ 2) (map_pow (specP Q) a 2)).symm
  rw [L.mem_AMF_iff] at ha
  have hW := key d.nondeg ha.1 hm.1
  have hV := key d.nondeg_QV ha.2 hm.2
  exact d.G_ext (by simpa using hW.eq) (by simpa using hV.eq)

/-- **`M(x) = G` up to the centre for elliptic regular `x`**: `a_{M(x)} = a_G`, as `H_M` is
bounded on `A_M(F) ⊆ G_x(F)` modulo `A_G(F)`, and `H_M(A_M(F))` spans `a_M`. -/
private theorem aG_eq_top_of_mem_ellRegSet {L : d.ReducedLeviDatum} {x : ↥d.G} (hL : L.IsMx x)
    (hx : x ∈ d.ellRegSet) : L.aG = ⊤ := by
  refine L.aG_eq_top_of_single_mem fun c => L.single_mem_aG ?_
  by_contra hc
  obtain ⟨C, hC, hCT⟩ := QuotientGroup.exists_isCompact_subset_image_mk (H := d.AG) hx.2
  -- `H_M` is bounded on `G_x(F) ⊆ M(F)`
  set ι : ↥(d.centG x) → ↥L.M := fun g => ⟨g, hL.centG_le g.2⟩
  have hι : Continuous ι := continuous_subtypeVal.subtype_mk _
  have hC' := (d.isClosedEmbedding_centG x).isCompact_preimage hC
  obtain ⟨B, hB⟩ := hC'.exists_bound_of_continuousOn
    (((continuous_apply c).comp L.continuous_HM).comp hι).continuousOn
  have hbd : ∀ m : ↥L.M, (m : ↥d.G) ∈ d.centG x → ‖L.HM m c‖ ≤ B := by
    intro m hm
    obtain ⟨k, hk, hky⟩ := hCT ⟨m, hm, rfl⟩
    have ha : k⁻¹ * m ∈ d.AG := QuotientGroup.eq.1 hky
    have hka : (m : ↥d.G) = k * (k⁻¹ * m) := by group
    have haT : k⁻¹ * m ∈ d.centG x := Subgroup.center_le_centralizer _ (d.AG_le_center ha)
    have hkT : k ∈ d.centG x := by
      rw [show k = m * (k⁻¹ * m)⁻¹ by rw [hka]; group]
      exact (d.centG x).mul_mem hm ((d.centG x).inv_mem haT)
    rw [show m = ι ⟨k, hkT⟩ * ι ⟨k⁻¹ * m, haT⟩ from Subtype.ext hka, L.HM_mul,
      Pi.add_apply, L.HM_apply_eq_zero_of_mem_AG (m := ι ⟨k⁻¹ * m, haT⟩) ha hc, add_zero]
    exact hB ⟨k, hkT⟩ hk
  -- hence `H_M(a)_c = 0` on `A_M(F)`
  have h0 : ∀ a : ↥L.M, (a : ↥d.G) ∈ L.AMF → L.HM a c = 0 := by
    intro a ha
    have hpow : ∀ n : ℕ, L.HM (a ^ n) c = n * L.HM a c := fun n => by
      induction n with
      | zero => simp [L.HM_one]
      | succ n ih => rw [pow_succ, L.HM_mul, Pi.add_apply, ih]; push_cast; ring
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_gt (B / ‖L.HM a c‖)
    rw [div_lt_iff₀ (norm_pos_iff.2 hne)] at hn
    have h := hbd (a ^ (2 * n)) (by
      rw [Subgroup.mem_centralizer_singleton_iff, pow_mul]
      exact (((commute_sq_of_mem_AMF L ha hL.mem).pow_right n).symm).eq)
    rw [hpow, norm_mul, Nat.cast_mul, norm_mul] at h
    simp only [Nat.cast_ofNat, Real.norm_ofNat, Real.norm_natCast] at h
    nlinarith [norm_nonneg (L.HM a c),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (norm_nonneg (L.HM a c))]
  have hle : Submodule.span ℝ L.HMAMF ≤ LinearMap.ker (LinearMap.proj (R := ℝ) c) :=
    Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact h0 a.1 a.2)
  rw [L.span_HMAMF_eq_top] at hle
  simpa using hle (Submodule.mem_top (x := Pi.single c (1 : ℝ)))


/-! ## Quasi-characters of the abelian Lie algebra `𝔤_x(F)` -/

section Regular

variable {x : ↥d.G}

local notation "𝔱" => lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)

/-- For `x` regular, `(𝔤_x)_X = 𝔤_x` for `X ∈ 𝔤_x`. -/
private theorem lieCentralizer_eq_self_of_regular (hx : x ∈ regularSet d.G d.lie) {X : d.ambient}
    (hX : X ∈ 𝔱) : lieCentralizer 𝔱 X = 𝔱 :=
  le_antisymm inf_le_left fun Y hY => mem_lieCentralizer.2
    ⟨hY, isLieAbelian_iff_forall_commute.1 hx.2 X hX Y hY⟩

/-- For `x` regular, the elements of `𝔤_x(F)` near `0` are regular semisimple in `𝔤_x`. -/
private theorem eventually_isRegularSS_of_regular (hx : x ∈ regularSet d.G d.lie) :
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

/-- For `x` regular, `0` is the only nilpotent element of `𝔤_x(F)`: a small multiple of it is
semisimple. -/
private theorem eq_zero_of_isNilpotent_of_regular (hx : x ∈ regularSet d.G d.lie) {N : d.ambient}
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

/-- **For `x` regular a quasi-character of `𝔤_x(F)` is locally constant near every semisimple
`X`**: the only nilpotent orbit is `0`, and `ĵ(0, ·) = 1` near `0`. -/
private theorem eventually_eq_of_isLieQC_of_regular (hx : x ∈ regularSet d.G d.lie)
    (ψ : NontrivialAddChar F) {θ' : ↥𝔱 → ℂ}
    (hθ : IsLieQuasiCharacter (grpCentralizer d.G (x : d.ambientˣ)) 𝔱 d.bilin ψ θ') {X : ↥𝔱}
    (hX : IsSS F (X : d.ambient)) : ∀ᶠ Z in 𝓝 X, θ' Z = θ' X := by
  have := isTopologicalRing_of_moduleTopology F d.ambient
  obtain ⟨c, -, U, hU, hexp⟩ := hθ.2 X hX
  have h𝔱 := lieCentralizer_eq_self_of_regular hx X.2
  have hsum : ∀ Y ∈ 𝔱, IsRegularSS 𝔱 Y →
      ∑ᶠ O, c O * jHat (lieGrpCentralizer (grpCentralizer d.G (x : d.ambientˣ)) (X : d.ambient))
        (lieCentralizer 𝔱 (X : d.ambient)) d.bilin ψ O Y = c (zeroOrbit _ _) := by
    generalize lieGrpCentralizer (grpCentralizer d.G (x : d.ambientˣ)) (X : d.ambient) = H at c
    generalize lieCentralizer 𝔱 (X : d.ambient) = L at c h𝔱
    subst h𝔱
    intro Y hY hYr
    have hO : ∀ O : NilOrbit H 𝔱, O = zeroOrbit H 𝔱 := fun O => by
      induction O using Quotient.inductionOn with
      | h N =>
        obtain ⟨N, hN, hn⟩ := N
        obtain rfl := eq_zero_of_isNilpotent_of_regular hx hN hn
        rfl
    rw [finsum_eq_single _ (zeroOrbit _ _) fun O h => (h (hO O)).elim,
      jHat_zeroOrbit_eq_one_of_isRegularSS _ _ _ ψ
        (restrictForm_lieCentralizer_nondegenerate d x hx.1)
        (isOpen_setOf_isRegularSS_lieCentralizer d x hx.1) hY hYr, mul_one]
  have key : ∀ Y ∈ U, Y ∈ 𝔱 → IsRegularSS 𝔱 Y → ∀ Z : ↥𝔱, (Z : d.ambient) = X + Y →
      θ' Z = c (zeroOrbit _ _) := fun Y hYU hY hYr Z hZ => by
    rw [hexp Y hYU (h𝔱.symm ▸ hY) (h𝔱.symm ▸ hYr) Z hZ, hsum Y hY hYr]
  have hev : ∀ᶠ Y in 𝓝 (0 : d.ambient), Y ∈ 𝔱 → ∀ Z : ↥𝔱, (Z : d.ambient) = X + Y →
      θ' Z = c (zeroOrbit _ _) := by
    filter_upwards [hU, eventually_isRegularSS_of_regular hx] with Y h1 h2 hY
    exact key Y h1 hY (h2 hY)
  have h0 := hev.self_of_nhds (zero_mem _) X (by simp)
  have hc : Continuous fun Z : ↥𝔱 => (Z : d.ambient) - X :=
    continuous_subtypeVal.sub continuous_const
  have ht : Tendsto (fun Z : ↥𝔱 => (Z : d.ambient) - X) (𝓝 X) (𝓝 0) := by
    simpa using hc.tendsto X
  filter_upwards [ht.eventually hev] with Z hZ
  rw [hZ (sub_mem Z.2 X.2) Z (by abel), h0]

end Regular

/-! ## Conjugation by a small open subgroup -/

/-- **`{k y k⁻¹ : k ∈ K', y ∈ O}` is a neighbourhood of `y₀ ∈ O`**, for `O ⊆ G_x(F)` open in
`G_x(F)`, `K'` an open subgroup and `η_x^G(y₀) ≠ 0`. -/
private theorem conj_mem_nhds_of_descentJac_ne_zero {x : ↥d.G} {O : Set ↥d.G}
    (hO : IsOpen (Subtype.val ⁻¹' O : Set ↥(d.centG x))) {K' : Subgroup ↥d.G}
    (hK' : IsOpen (K' : Set ↥d.G)) {y₀ : ↥d.G} (hy₀ : y₀ ∈ O) (hy₀x : y₀ ∈ d.centG x)
    (hη : descentJac d.lie (x : d.ambientˣ) (y₀ : d.ambientˣ) ≠ 0) :
    {g : ↥d.G | ∃ k ∈ K', ∃ y ∈ O, g = k * y * k⁻¹} ∈ 𝓝 y₀ := by
  have := isTopologicalRing_of_moduleTopology F d.ambient
  set ι : ↥d.G → d.ambient := fun g => ((g : d.ambientˣ) : d.ambient) with hι
  have hιc : Continuous ι := Units.continuous_val.comp continuous_subtypeVal
  have hemb : IsEmbedding ι := (isEmbedding_units_val F (A := d.ambient)).comp .subtypeVal
  obtain ⟨O₁, hO₁, hOe⟩ := (hemb.comp IsEmbedding.subtypeVal).isInducing.isOpen_iff.1 hO
  have hOm : ∀ c ∈ d.centG x, ι c ∈ O₁ ↔ c ∈ O := fun c hc =>
    Set.ext_iff.1 hOe ⟨c, hc⟩
  obtain ⟨K₁, hK₁, hKe⟩ := hemb.isInducing.isOpen_iff.1 hK'
  have hKm : ∀ k, ι k ∈ K₁ ↔ k ∈ K' := fun k => Set.ext_iff.1 hKe k
  obtain ⟨Ui, hUi, hinv⟩ := expA_mul_expA_neg F (A := d.ambient)
  have hexpK : expA F ⁻¹' K₁ ∈ 𝓝 (0 : d.ambient) :=
    (continuousAt_expA_at_zero (F := F)).preimage_mem_nhds
      (by rw [expA_zero_eq_one]; exact hK₁.mem_nhds ((hKm 1).2 (one_mem _)))
  have hexpO : (fun Y : d.ambient => ι y₀ * expA F Y) ⁻¹' O₁ ∈ 𝓝 (0 : d.ambient) := by
    refine (continuousAt_const.mul (continuousAt_expA_at_zero (F := F))).preimage_mem_nhds ?_
    simpa [expA_zero_eq_one] using hO₁.mem_nhds ((hOm y₀ hy₀x).2 hy₀)
  have hys : Commute (y₀ : d.ambientˣ) (x : d.ambientˣ) :=
    congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 hy₀x).eq
  have hloc := eventually_eq_expA_mul_expA_conj F (H := d.G) (𝔥 := d.lie)
    ((eventually_expA_mem_G d).mono fun Y h hY => by
      obtain ⟨g, hg⟩ := h hY; exact ⟨g, g.2, hg⟩)
    ((eventually_mem_lie_of_expA_mem d).mono fun Y h g hg hgY => h ⟨g, hg⟩ hgY)
    (x := (x : d.ambientˣ)) (z := (y₀ : d.ambientˣ)) y₀.2 (congrArg Units.val hys.eq)
    (fun X hX => d.conj_mem_lie y₀ hX) hη
    (inter_mem (inter_mem (inter_mem (eventually_expA_mem_G d) hUi) hexpK) hexpO)
  filter_upwards [(hιc.tendsto y₀).eventually hloc] with g hg
  obtain ⟨Q, hQ, ⟨⟨⟨hQe, hQi⟩, hQK⟩, -⟩, Y, hY, hYx, ⟨⟨⟨hYe, -⟩, -⟩, hYO⟩, hgeq⟩ :=
    hg (g : d.ambientˣ) g.2 rfl
  obtain ⟨k, hk⟩ := hQe hQ
  obtain ⟨y, hy⟩ := hYe hY
  have hyx : y ∈ d.centG x := Subgroup.mem_centralizer_singleton_iff.2 <|
    Subtype.ext <| Units.ext <| by
      change ι y * ι x = ι x * ι y
      rw [show ι y = expA F Y from hy]
      exact (commute_expA_of_commute (F := F) (show Commute (ι x) Y from hYx)).eq.symm
  refine ⟨k, (hKm k).1 (by rw [show ι k = _ from hk]; exact hQK), y₀ * y,
    (hOm _ ((d.centG x).mul_mem hy₀x hyx)).1 ?_, Subtype.ext (Units.ext ?_)⟩
  · change ι y₀ * ι y ∈ O₁
    rw [show ι y = _ from hy]; exact hYO
  · change ι g = ι k * (ι y₀ * ι y) * ι k⁻¹
    have hkinv : ι k⁻¹ = expA F (-Q) := by
      have h1 : ι k * expA F (-Q) = 1 := by rw [show ι k = _ from hk]; exact hinv Q hQi
      calc ι k⁻¹ = ι k⁻¹ * (ι k * expA F (-Q)) := by rw [h1, mul_one]
        _ = expA F (-Q) := by
          rw [← mul_assoc, show ι k⁻¹ * ι k = ι (k⁻¹ * k) from rfl, inv_mul_cancel]
          exact one_mul _
    rw [hkinv, show ι k = _ from hk, show ι y = _ from hy]; exact hgeq

/-! ## The volume of `G_x(F)\G_x(F) K'` -/

/-- **`0 < vol(G_x(F)\G_x(F) K') < ∞`** for a compact open subgroup `K'`. -/
private theorem orbQuotMeasure_image_mk_ne_zero {x : ↥d.G} (hx : x ∈ regularSet d.G d.lie)
    (μ : Measure ↥(d.centG x)) [μ.IsHaarMeasure] {K' : Subgroup ↥d.G}
    (ho : IsOpen (K' : Set ↥d.G)) (hc : IsCompact (K' : Set ↥d.G)) :
    ((d.orbQuotMeasure x μ) (CosetSpace.mk (d.centG x).subtype '' K')).toReal ≠ 0 := by
  have := GGPData.isMulRightInvariant_of_mem_regularSet hx μ
  set ι := (d.centG x).subtype
  set m := d.orbQuotMeasure x μ
  have hKc : IsCompact (CosetSpace.mk ι '' (K' : Set ↥d.G)) :=
    hc.image (CosetSpace.continuous_mk ι)
  refine ENNReal.toReal_ne_zero.2 ⟨fun h0 => ?_, hKc.measure_lt_top.ne⟩
  -- the Weil formula for `1_{K'}`
  set φ : ↥d.G → ℝ := (K' : Set ↥d.G).indicator (LocallyConstant.const _ 1)
  have hφ : Continuous φ :=
    (LocallyConstant.indicator (LocallyConstant.const _ (1 : ℝ)) ⟨hc.isClosed, ho⟩).continuous
  have hφc : HasCompactSupport φ := HasCompactSupport.intro hc fun g hg =>
    Set.indicator_of_notMem hg _
  have h := d.orbQuotMeasure_spec μ φ hφ hφc
  have hpos : 0 < ∫ g, φ g ∂(Measure.haar : Measure ↥d.G) :=
    hφ.integral_pos_of_hasCompactSupport_nonneg_ne_zero hφc
      (fun g => Set.indicator_nonneg (fun _ _ => zero_le_one) g) (x := 1)
      (by simp [φ])
  refine hpos.ne' (h.trans (integral_eq_zero_of_ae ?_))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with q hq
  refine integral_eq_zero_of_ae (Eventually.of_forall fun s => Set.indicator_of_notMem ?_ _)
  intro hs
  exact hq ⟨_, hs, by
    conv_rhs => rw [← CosetSpace.mk_out ι q]
    exact (CosetSpace.mk_eq_mk_iff ι _ _).2 ((CosetSpace.rel_iff ι _ _).2 ⟨s⁻¹, by simp [ι]⟩)⟩


/-! ## The whole statement at a regular element -/

/-- **(V) The whole statement of `waldspurger2010_lift_ell` at every regular `x`**, for every datum,
every `y` and every quasi-character `θ'`, proved without it.  The hypotheses make `x` elliptic
regular and `T = Z_G(x)(F)` the common centralizer of the points `x e^X`, `X ∈ ω`.  For a compact
open subgroup `K'` the function `f(k x e^X k⁻¹) = c⁻¹ θ'(X)`, `k ∈ K'`, `X ∈ ω`, `0` elsewhere, is
well defined by rigidity near `x`, and it is supported in elliptic regular elements, so it is
strongly cuspidal and `v_M = 1`.  Its orbital integral at `x e^X` is over `T\T K'`, of volume
`c`. -/
theorem waldspurger2010_lift_ell_of_regular (d : GGPData F) {x y : ↥d.G}
    (hx : x ∈ regularSet d.G d.lie) (hy : y ∈ ellipticRegularSet d.G d.lie d.AG)
    (hyx : Subgroup.centralizer ({y} : Set ↥d.G) ≤ Subgroup.centralizer {x})
    {ω₀ : Set d.ambient} (hω₀ : ω₀ ∈ 𝓝 (0 : d.ambient)) :
    type_of% (waldspurger2010_lift_ell d x y hx.1 hy hyx hω₀) := by
  classical
  have := isTopologicalRing_of_moduleTopology F d.ambient
  have := t2Space_of_moduleTopology F d.ambient
  -- `x` is elliptic regular
  have hself : ∀ z : ↥d.G, z ∈ d.centG z := fun z => Subgroup.mem_centralizer_singleton_iff.2 rfl
  have hsymm : ∀ {a b : ↥d.G}, a ∈ d.centG b → b ∈ d.centG a := fun h =>
    Subgroup.mem_centralizer_singleton_iff.2 (Subgroup.mem_centralizer_singleton_iff.1 h).symm
  have hxell : x ∈ d.ellRegSet := by
    refine ⟨hx, ?_⟩
    rw [show Subgroup.centralizer ({x} : Set ↥d.G) = Subgroup.centralizer {y} from
      le_antisymm (GGPData.centG_le_centG_of_mem hx (hsymm (hyx (hself y)))) hyx]
    exact hy.2
  have hT : ∀ {a b : ↥d.G}, a ∈ d.centG x → b ∈ d.centG x → a * b * a⁻¹ = b := fun ha hb => by
    rw [(GGPData.commute_of_mem_centG hx ha hb).eq, mul_inv_cancel_right]
  -- a good neighbourhood on which the points `x e^X` are regular, close to `x`
  obtain ⟨U₁, hU₁, hrig⟩ := exists_nhds_commute_of_mul_eq_mul (𝕜 := F) hx.1
  obtain ⟨S₁, hS₁o, hxS₁, -, hS₁⟩ := exists_isOpen_descentJac_ne_zero d.lie hx.1
  obtain ⟨N₁, hN₁, hreg⟩ := exists_nhds_mul_expA_mem_regularSet d x hx.1
  have hexpx : (fun Y : d.ambient => ((x : d.ambientˣ) : d.ambient) * expA F Y) ⁻¹' (U₁ ∩ S₁) ∈
      𝓝 (0 : d.ambient) := by
    refine (continuousAt_const.mul (continuousAt_expA_at_zero (F := F))).preimage_mem_nhds ?_
    simpa [expA_zero_eq_one] using ⟨hU₁, hS₁o.mem_nhds hxS₁⟩
  set N : Set d.ambient := ω₀ ∩ N₁ ∩ {Y | Y ∈ lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient) →
    IsRegularSS (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) Y} ∩
    (fun Y : d.ambient => ((x : d.ambientˣ) : d.ambient) * expA F Y) ⁻¹' (U₁ ∩ S₁)
  have hN : N ∈ 𝓝 0 := inter_mem
    (inter_mem (inter_mem hω₀ hN₁) (eventually_isRegularSS_of_regular hx)) hexpx
  obtain ⟨ω, E, Ω, h1, h2, h3, h4, h5, ⟨Γ, -, hΓ, hωΓ⟩, hEx, hEo, -, ⟨e, he⟩, h6, h7, hΩi, h8, h9,
    h10⟩ := waldspurger_goodNbhd d x hx.1 hN
  have hET : ∀ X : ↥ω, (e X : ↥d.G) ∈ d.centG x := fun X =>
    Subgroup.mem_centralizer_singleton_iff.2 (hEx _ (e X).2)
  -- `Z_G(x)(F)` acts trivially on `ω`
  have htriv : ∀ X ∈ ω, ∀ g : ↥d.G, g * x = x * g → ∀ Y : d.ambient,
      X = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) → X = Y := by
    intro X hX g hg Y hXY
    have hgT : g ∈ d.centG x := Subgroup.mem_centralizer_singleton_iff.2 hg
    have hY : Y ∈ ω := by
      have := h5 g⁻¹ (Subgroup.mem_centralizer_singleton_iff.1 ((d.centG x).inv_mem hgT)) X hX
      simpa [hXY, mul_assoc] using this
    have h := GGPData.expHomeo_conj d e he ⟨X, hX⟩ g hY hXY
    rw [hT hgT (hET _)] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  have hωN : ω ⊆ N := fun X hX => by
    obtain ⟨g, hg, Y, hY, hXY⟩ := h10 X hX
    exact (htriv X hX g hg Y hXY).symm ▸ hY
  have hωΓ' : ω ⊆ Γ := fun X hX => by
    obtain ⟨g, hg, Y, hY, hXY⟩ := hωΓ X hX
    exact (htriv X hX g hg Y hXY).symm ▸ hY
  have hωc : CompactSpace ↥ω := by
    have hcl : IsClosed ω := by
      have h𝔱c : IsClosed (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient) :
        Set d.ambient) := Submodule.isClosed_of_finiteDimensional (𝕜 := F)
          (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)).toSubmodule
      have h := h𝔱c.isClosedEmbedding_subtypeVal.isClosedMap _ h4
      convert h using 1
      exact Set.ext fun X => ⟨fun hX => ⟨⟨X, h1 hX⟩, hX, rfl⟩, by rintro ⟨X, hX, rfl⟩; exact hX⟩
    exact isCompact_iff_compactSpace.1 (hΓ.of_isClosed_subset hcl hωΓ')
  -- the points `z(X) = x e^X`
  set z : ↥ω → ↥d.G := fun X => x * e X
  have hz : ∀ X : ↥ω, ((z X : d.ambientˣ) : d.ambient) =
      ((x : d.ambientˣ) : d.ambient) * expA F (X : d.ambient) := fun X => by simp [z, he]
  have hzc : Continuous z := continuous_const.mul (continuous_subtypeVal.comp e.continuous)
  have hzT : ∀ X, z X ∈ d.centG x := fun X => (d.centG x).mul_mem (hself x) (hET X)
  have hzr : ∀ X, z X ∈ regularSet d.G d.lie := fun X =>
    hreg X (hωN X.2).1.1.2 (h1 X.2) ((hωN X.2).1.2 (h1 X.2)) _ (hz X)
  have hzC : ∀ X, d.centG (z X) = d.centG x := fun X =>
    le_antisymm (GGPData.centG_le_centG_of_mem (hzr X) (hzT X))
      (GGPData.centG_le_centG_of_mem hx (hsymm (hzT X)))
  have hzell : ∀ X, z X ∈ d.ellRegSet := fun X => ⟨hzr X, by
    rw [show Subgroup.centralizer ({z X} : Set ↥d.G) = Subgroup.centralizer {x} from hzC X]
    exact hxell.2⟩
  have hzrig : ∀ (X X' : ↥ω) (g : ↥d.G), g * z X * g⁻¹ = z X' → g ∈ d.centG x ∧ X = X' := by
    intro X X' g hg
    have hU : ∀ X : ↥ω, ((z X : d.ambientˣ) : d.ambient) ∈ U₁ := fun X => by
      rw [hz]; exact (hωN X.2).2.1
    have hc : ∀ X : ↥ω, Commute ((z X : d.ambientˣ) : d.ambient) ((x : d.ambientˣ) : d.ambient) :=
      fun X => congrArg (fun g : ↥d.G => ((g : d.ambientˣ) : d.ambient))
        (Subgroup.mem_centralizer_singleton_iff.1 (hzT X))
    have hgx := hrig _ (hU X) _ (hU X') (hc X) (hc X') ((g : d.ambientˣ) : d.ambient)
      (congrArg (fun g : ↥d.G => ((g : d.ambientˣ) : d.ambient)) (mul_inv_eq_iff_eq_mul.1 hg))
    have hgT : g ∈ d.centG x :=
      Subgroup.mem_centralizer_singleton_iff.2 (Subtype.ext (Units.ext hgx.eq))
    refine ⟨hgT, e.injective (Subtype.ext (mul_left_cancel (a := x) ?_))⟩
    rw [hT hgT (hzT X)] at hg
    exact hg
  have hΩmem : ∀ (g : ↥d.G) (X : ↥ω), g * z X * g⁻¹ ∈ Ω := fun g X => by
    rw [h8]; exact ⟨g, _, (e X).2, rfl⟩
  have hΩell : Ω ⊆ d.ellRegSet := by
    rw [h8]
    rintro _ ⟨g, w, hw, rfl⟩
    have h := conj_mem_ellRegSet d g (hzell (e.symm ⟨w, hw⟩))
    simpa [z] using h
  refine ⟨ω, Ω, h1, h2, h3, h4, h5, fun X hX => ?_, h6, h7, goodNbhd_eq_conj_mul_expA e he h8, h9,
    fun θ' hθ' hsupp => ?_⟩
  · obtain ⟨g, hg, Y, hY, hXY⟩ := h10 X hX
    exact ⟨g, hg, Y, hY.1.1.1, hXY⟩
  -- if `M(x)` has no special presentation the value clause is vacuous
  by_cases hex : ∃ (L : d.ReducedLeviDatum) (K : d.GoodK L.toFlagLeviDatum), L.IsMx x ∧ K.IsSpecial
  swap
  · refine ⟨0, zero_mem _, fun FW FV _ p _ => by simp, fun θ hθ X w hX hw hwr => ?_⟩
    obtain rfl : w = z ⟨X, hX⟩ := Subtype.ext (Units.ext (hw.trans (hz ⟨X, hX⟩).symm))
    obtain ⟨L, K, hL, hK⟩ := (hθ _ hwr).1
    exact (hex ⟨L, K, hL.of_centG_eq hx (hzC _).symm, hK⟩).elim
  obtain ⟨L, K, hL, hK⟩ := hex
  obtain ⟨K', hK'o, hK'c, -⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥d.G) _ univ_mem
  set ν := d.orbQuotMeasure x (L.dcMeasure x)
  have hdc := L.isDcMeasure_dcMeasure hL.exists_isDcMeasure
  have := hdc.1
  set c : ℂ := ((ν (CosetSpace.mk (d.centG x).subtype '' K')).toReal : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.2 (orbQuotMeasure_image_mk_ne_zero hx _ hK'o hK'c)
  -- the function `f`
  set τ : ↥ω → ℂ := fun X => θ' ⟨X, h1 X.2⟩
  set P : ↥d.G → ↥ω → Prop := fun g X => ∃ k ∈ K', g = k * z X * k⁻¹
  have hPu : ∀ {g X X'}, P g X → P g X' → X = X' := by
    rintro g X X' ⟨k, -, rfl⟩ ⟨k', -, h⟩
    refine (hzrig X X' (k'⁻¹ * k) ?_).2
    calc k'⁻¹ * k * z X * (k'⁻¹ * k)⁻¹ = k'⁻¹ * (k * z X * k⁻¹) * k' := by group
      _ = z X' := by rw [h]; group
  set f : ↥d.G → ℂ := fun g => if h : ∃ X, P g X then c⁻¹ * τ h.choose else 0
  have hfP : ∀ {g X}, P g X → f g = c⁻¹ * τ X := fun {g X} h => by
    have hE : ∃ X, P g X := ⟨X, h⟩
    simp only [f, hE, ↓reduceDIte]
    rw [hPu hE.choose_spec h]
  have hf0 : ∀ {g}, (¬ ∃ X, P g X) → f g = 0 := fun h => by simp only [f, h, ↓reduceDIte]
  have hScpt : IsCompact {g | ∃ X, P g X} := by
    have h : IsCompact ((fun p : ↥d.G × ↥ω => p.1 * z p.2 * p.1⁻¹) ''
        ((K' : Set ↥d.G) ×ˢ Set.univ)) :=
      (hK'c.prod isCompact_univ).image
        ((continuous_fst.mul (hzc.comp continuous_snd)).mul continuous_fst.inv)
    convert h using 1
    ext g
    constructor
    · rintro ⟨X, k, hk, rfl⟩; exact ⟨(k, X), ⟨hk, trivial⟩, rfl⟩
    · rintro ⟨⟨k, X⟩, ⟨hk, -⟩, rfl⟩; exact ⟨X, k, hk, rfl⟩
  have hf : f ∈ testFunctions ↥d.G := by
    refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_,
      HasCompactSupport.intro hScpt fun g hg => hf0 hg⟩
    by_cases hg : ∃ X, P g X
    swap
    · filter_upwards [hScpt.isClosed.isOpen_compl.mem_nhds hg] with g' hg'
      rw [hf0 hg, hf0 hg']
    obtain ⟨X, k, hk, rfl⟩ := hg
    -- near `z(X)` in `Z_G(x)(F)`, `θ'` is constant
    obtain ⟨ψ⟩ := nonempty_nontrivialAddChar (F := F)
    have hτ : ∀ᶠ X' in 𝓝 X, τ X' = τ X := by
      have hc' : Continuous fun X : ↥ω =>
        (⟨X, h1 X.2⟩ : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) :=
        continuous_subtypeVal.subtype_mk _
      exact (hc'.tendsto X).eventually (eventually_eq_of_isLieQC_of_regular hx ψ (hθ' ψ)
        (X := ⟨X, h1 X.2⟩) ((hωN X.2).1.2 (h1 X.2)).1)
    obtain ⟨V, hV, hVo, hXV⟩ := eventually_nhds_iff.1 hτ
    have hO : IsOpen (Subtype.val ⁻¹' (z '' V) : Set ↥(d.centG x)) := by
      -- `e(V)` is open in `E`, and `E` is open in `Z_G(x)(F)`
      obtain ⟨O₁, hO₁, hO₁e⟩ := isOpen_induced_iff.1 (e.isOpenMap V hVo)
      obtain ⟨O₂, hO₂, hO₂e⟩ := isOpen_induced_iff.1 hEo
      refine isOpen_induced_iff.2 ⟨(fun g => x⁻¹ * g) ⁻¹' (O₁ ∩ O₂),
        (hO₁.inter hO₂).preimage (continuous_const.mul continuous_id), ?_⟩
      ext ⟨t, ht⟩
      constructor
      · rintro ⟨ht₁, ht₂⟩
        have htx : x⁻¹ * t ∈ d.centG x := (d.centG x).mul_mem ((d.centG x).inv_mem (hself x)) ht
        have htE : x⁻¹ * t ∈ E := (Set.ext_iff.1 hO₂e
          ⟨x⁻¹ * t, Subgroup.mem_centralizer_singleton_iff.1 htx⟩).1 ht₂
        obtain ⟨X', hX', h⟩ := (Set.ext_iff.1 hO₁e ⟨x⁻¹ * t, htE⟩).1 ht₁
        exact ⟨X', hX', by simp [z, h]⟩
      · rintro ⟨X', hX', rfl⟩
        have h : x⁻¹ * z X' = e X' := by simp [z]
        change x⁻¹ * z X' ∈ O₁ ∩ O₂
        rw [h]
        exact ⟨(Set.ext_iff.1 hO₁e (e X')).2 ⟨X', hX', rfl⟩,
          (Set.ext_iff.1 hO₂e ⟨e X', hEx _ (e X').2⟩).2 (e X').2⟩
    have hη : descentJac d.lie (x : d.ambientˣ) (z X : d.ambientˣ) ≠ 0 :=
      hS₁ _ (by rw [hz]; exact (hωN X.2).2.2) (congrArg
        (fun g : ↥d.G => ((g : d.ambientˣ) : d.ambient))
        (Subgroup.mem_centralizer_singleton_iff.1 (hzT X))) fun Y hY => d.conj_mem_lie (z X) hY
    have hN := conj_mem_nhds_of_descentJac_ne_zero hO hK'o ⟨X, hXV, rfl⟩ (hzT X) hη
    have ht : Tendsto (fun g : ↥d.G => k⁻¹ * g * k) (𝓝 (k * z X * k⁻¹)) (𝓝 (z X)) := by
      have hcont : Continuous fun g : ↥d.G => k⁻¹ * g * k := by fun_prop
      simpa [mul_assoc] using hcont.tendsto (k * z X * k⁻¹)
    filter_upwards [ht hN] with g hg
    obtain ⟨k₁, hk₁, _, ⟨X', hX', rfl⟩, hgk⟩ := hg
    replace hgk : k⁻¹ * g * k = k₁ * z X' * k₁⁻¹ := hgk
    rw [hfP (X := X') ⟨k * k₁, K'.mul_mem hk hk₁, ?_⟩, hfP (X := X) ⟨k, hk, rfl⟩, hV X' hX']
    calc g = k * (k⁻¹ * g * k) * k⁻¹ := by group
      _ = _ := by rw [hgk]; group
  refine ⟨f, hf, fun FW FV hP p hp => ?_, fun θ hθ X w hX hw hwr => ?_⟩
  · -- `f` vanishes on proper parabolic subgroups
    refine integral_eq_zero_of_ae (Eventually.of_forall fun u => hf0 ?_)
    rintro ⟨X, k, -, h⟩
    refine notMem_of_mem_whittB h6 h7 hΩi hΩell hP
      ((d.whittB FW FV).mul_mem hp (d.whittU_le_whittB FW FV u.2)) ?_
    rw [h]; exact hΩmem k X
  · obtain rfl : w = z ⟨X, hX⟩ := Subtype.ext (Units.ext (hw.trans (hz ⟨X, hX⟩).symm))
    set X₀ : ↥ω := ⟨X, hX⟩
    have hLz : L.IsMx (z X₀) := hL.of_centG_eq hwr (hzC _)
    have hfT : ∀ t ∈ d.centG x, ∀ g, f ((t * g)⁻¹ * z X₀ * (t * g)) = f (g⁻¹ * z X₀ * g) :=
      fun t ht g => by rw [d.conj_mul_of_mem_centG (z X₀) ((hzC X₀).symm ▸ ht)]
    rw [(hθ _ hwr).2 L K hLz hK,
      L.thetaFBP_of_aG_eq_top_eq_integral (aG_eq_top_of_mem_ellRegSet hL hxell),
      L.integral_orbQuotMeasure_dcMeasure_congr (hzC X₀) (fun g => f (g⁻¹ * z X₀ * g))]
    have hint : ∀ q : d.CentQuot x, f ((CosetSpace.out _ q)⁻¹ * z X₀ * CosetSpace.out _ q) =
        (CosetSpace.mk (d.centG x).subtype '' (K' : Set ↥d.G)).indicator
          (fun _ => c⁻¹ * τ X₀) q := by
      intro q
      by_cases hq : q ∈ CosetSpace.mk (d.centG x).subtype '' (K' : Set ↥d.G)
      · rw [Set.indicator_of_mem hq]
        obtain ⟨k, hk, rfl⟩ := hq
        rw [
          d.apply_out_mk_of_mul_left x (Φ := fun g => f (g⁻¹ * z X₀ * g)) hfT k]
        exact hfP ⟨k⁻¹, K'.inv_mem hk, by rw [inv_inv]⟩
      · rw [Set.indicator_of_notMem hq]
        refine hf0 ?_
        rintro ⟨X', k, hk, h⟩
        set g := CosetSpace.out (d.centG x).subtype q
        have hgk : g * k ∈ d.centG x := by
          refine (hzrig X' X₀ (g * k) ?_).1
          calc g * k * z X' * (g * k)⁻¹ = g * (k * z X' * k⁻¹) * g⁻¹ := by group
            _ = z X₀ := by rw [← h]; group
        refine hq ⟨k⁻¹, K'.inv_mem hk, ?_⟩
        conv_rhs => rw [← CosetSpace.mk_out _ q]
        refine (CosetSpace.mk_eq_mk_iff _ _ _).2 ((CosetSpace.rel_iff _ _ _).2 ⟨⟨g * k, hgk⟩, ?_⟩)
        simp [g]
    simp_rw [hint]
    rw [integral_indicator (hK'c.image (CosetSpace.continuous_mk _)).measurableSet,
      setIntegral_const, Complex.real_smul]
    exact mul_inv_cancel_left₀ hc _

/-- **A nonzero instance, without the axiom**: at every elliptic regular `x` some strongly cuspidal
`f ∈ C_c^∞(G(F))` has `θ_f(x) = 1`, namely a lift of `θ' = 1_ω`. -/
theorem exists_lift_one_of_regular (d : GGPData F) {x : ↥d.G}
    (hx : x ∈ ellipticRegularSet d.G d.lie d.AG) :
    ∃ f ∈ testFunctions ↥d.G, IsStronglyCuspidalInline d f ∧
      ∀ θ : ↥d.G → ℂ, d.IsBPThetaF f θ → θ x = 1 := by
  obtain ⟨ω₀, hω₀, hdesc⟩ := d.exists_nhds_isLieQuasiCharacter_descendLie x hx.1.1
  obtain ⟨ω, Ω, -, h0, hωo, hωc, hωinv, hsmall, -, -, -, -, hlift⟩ :=
    waldspurger2010_lift_ell_of_regular d hx.1 hx le_rfl hω₀
  obtain ⟨f, hf, hcusp, hθ⟩ := hlift (d.descendLie x ω fun _ => 1)
    (fun ψ => hdesc ω hωo hωc hωinv hsmall ψ _ (isQuasiCharacter_const_one d ψ))
    (fun X hX => GGPData.descendLie_of_notMem _ hX)
  have hx0 : ((x : d.ambientˣ) : d.ambient) = ((x : d.ambientˣ) : d.ambient) *
      expA F (((0 : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) : d.ambient)) := by
    rw [ZeroMemClass.coe_zero, expA_zero_eq_one, mul_one]
  refine ⟨f, hf, hcusp, fun θ hB => ?_⟩
  rw [hθ θ hB 0 x h0 hx0 hx.1, GGPData.descendLie_eq _ (X := 0) h0 hx0]

end GSpinGGP.AxiomRedTeam
