/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GxScuspProdFn

/-!
# Saturation of good domains at `diag x` along the unipotent radicals of `G_x`

Let `x ∈ GSpin(W)(F)` be semisimple and `Ω_x ⊆ G_x(F)` open, closed and `G_x(F)`-invariant
(e.g. a good domain, `IsGoodDomain`).  For a parabolic subgroup `P = P_{F_W} × P_{F_V}` of `G`
containing `diag x`, `p ∈ (P ∩ G_x)(F)` and `u ∈ (U ∩ G_x)(F)`, `p u ∈ Ω_x ↔ p ∈ Ω_x`
(`mul_mem_iff_of_isClopen_conj`).  Hence the saturation hypothesis of
`isGxStronglyCuspidal_indicator_prodFn` holds for every good domain
(`isGxStronglyCuspidal_indicator_prodFn_of_isGoodDomain`).

The argument is the contraction argument of Beuzart-Plessis, Astérisque 418, p. 108 (multiplication
by an invariant function preserves strong cuspidality), for the group `G_x`: an element `c` of
`G_x(F)` contracting `(U ∩ G_x)(F)` gives `c^k (p u) c^{-k} → L` with `L` independent of `u`; a
closed invariant set containing `p u` (or `p`) contains `L`, and an open invariant set containing
`L` contains `p` (or `p u`) (`IsClopen.mem_iff_of_tendsto`).

* `exists_tendsto_conj_whittB`: a contractor of `P_{F_W} × P_{F_V}` in `G = GSpin(W) × GSpin(V)`
  with no central correction (`exists_tendsto_conj_pow_flagStab` in each factor).
* `exists_tendsto_conj_txParabolic`: a contractor of `T_x ∩ P_{F_W}` inside `T_x`, built from a
  splitting of the flag `F_W ∩ W''_x` with `P(x)`-stable weight spaces in which `W'_x` has weight
  `0` (`exists_flagSplitting_of_orth_of_mem_flagStab`).
* `mul_mem_iff_of_isClopen_conj`: the contractor of `G_x = centProd(G'_x × T_x × T_x)` is
  `centProd(c', c₁, c₂)`, with `c'` from `exists_tendsto_conj_whittB` for `G'_x` and `c₁`, `c₂`
  from `exists_tendsto_conj_txParabolic` for `T_x ∩ P_{F_W}` and `T_x ∩ P_{F''_V}`.
-/

noncomputable section

open CliffordAlgebra Module Filter Topology

namespace GSpinGGP

/-! ## 1. Clopen sets and contractions -/

/-- **Two points with sequences of the same limit**: if `f i ∈ S ↔ a ∈ S` and `g i ∈ S ↔ b ∈ S` for
all `i`, `f`, `g` tend to the same limit and `S` is open and closed, then `a ∈ S ↔ b ∈ S`. -/
theorem IsClopen.mem_iff_of_tendsto {X ι : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsClopen S) {l : Filter ι} [l.NeBot] {f g : ι → X} {a b L : X}
    (hf : Tendsto f l (𝓝 L)) (hg : Tendsto g l (𝓝 L)) (hfa : ∀ i, f i ∈ S ↔ a ∈ S)
    (hgb : ∀ i, g i ∈ S ↔ b ∈ S) : a ∈ S ↔ b ∈ S := by
  constructor
  · intro ha
    have hL : L ∈ S := hS.1.mem_of_tendsto hf (Eventually.of_forall fun i => (hfa i).2 ha)
    obtain ⟨i, hi⟩ := (hg.eventually (hS.2.mem_nhds hL)).exists
    exact (hgb i).1 hi
  · intro hb
    have hL : L ∈ S := hS.1.mem_of_tendsto hg (Eventually.of_forall fun i => (hgb i).2 hb)
    obtain ⟨i, hi⟩ := (hf.eventually (hS.2.mem_nhds hL)).exists
    exact (hfa i).1 hi

namespace GGPData

/-! ## 2. Contraction of `P_{F_W} × P_{F_V}` in `G` -/

section Whitt

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

/-- **A contractor of `P = P_{F_W} × P_{F_V}`**: some `c ∈ G(F)` has, for every `p ∈ P(F)`,
`c^k (p u) c^{-k} → L` for all `u ∈ U(F)`, with `L` independent of `u`
(`exists_tendsto_conj_pow_flagStab` in each factor). -/
theorem exists_tendsto_conj_whittB (d : GGPData F) (FW : IsotropicFlag d.QW)
    (FV : IsotropicFlag d.QV) :
    ∃ c : ↥d.G, ∀ p ∈ d.whittB FW FV, ∃ L : ↥d.G, ∀ u ∈ d.whittU FW FV,
      Tendsto (fun k : ℕ => c ^ k * (p * u) * (c ^ k)⁻¹) atTop (𝓝 L) := by
  obtain ⟨TW, hTW⟩ := exists_tendsto_conj_pow_flagStab d.nondeg FW
  obtain ⟨TV, hTV⟩ := exists_tendsto_conj_pow_flagStab d.nondeg_QV FV
  refine ⟨d.pair (TW, TV), fun p hp => ?_⟩
  obtain ⟨LW, hW⟩ := hTW _ hp.1
  obtain ⟨LV, hV⟩ := hTV _ hp.2
  refine ⟨d.pair (LW, LV), fun u hu => ?_⟩
  refine ((d.continuous_pair.tendsto _).comp ((hW _ hu.1).prodMk_nhds (hV _ hu.2))).congr
    fun k => d.G_ext ?_ ?_ <;>
  simp [d.fst_pair, d.snd_pair]

end Whitt

/-! ## 3. Contraction of the parabolic subgroups of `T_x` -/

section TxContraction

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)}

/-- **A contractor of `T_x ∩ P_{F_W}` inside `T_x`**, for `x` semisimple and `F_W` an `x`-stable
flag: some `c ∈ T_x(F)` has, for every `t ∈ (T_x ∩ P_{F_W})(F)`, `c^k (t v) c^{-k} → L` for all
`v ∈ (T_x ∩ N_{F_W})(F)`, with `L` independent of `v`.  With `F''` the flag of the members
`F_W ∩ W''_x` (elements of `T_x` are trivial on `W'_x`, so `T_x ∩ P_{F_W} ⊆ P_{F''}` and
`T_x ∩ N_{F_W} ⊆ N_{F''}`), take a splitting of `F''` in which `W'_x` has weight `0` and `P(x)`
preserves the weights (`exists_flagSplitting_of_orth_of_mem_flagStab`), the lift `T` of its
cocharacter, and `c = T ^ dim C(W)`: `P(T)` commutes with `P(x)`, so `T x T⁻¹ = s x` with
`s ^ dim C(W) = 1`, and `c` commutes with `x` and fixes `W'_x`. -/
theorem exists_tendsto_conj_txParabolic (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (Fl : IsotropicFlag d.QW) (hFl : x ∈ flagStab Fl) :
    ∃ c : ↥(d.torusOf x), ∀ t ∈ d.txParabolic x Fl, ∃ L : ↥(d.torusOf x),
      ∀ v ∈ d.txUnip x Fl, Tendsto (fun k : ℕ => c ^ k * (t * v) * (c ^ k)⁻¹) atTop (𝓝 L) := by
  classical
  -- the flag `F'' = F_W ∩ W''_x`
  set s : Fin (Fl.len + 1) → Submodule F (Fin d.m → F) := fun i => Fl.sub i ⊓ movedSub x
  have hs : Monotone s := fun _ _ h => inf_le_inf_right _ (Fl.strictMono.monotone h)
  have h0 : s 0 = ⊥ := by simp [s, Fl.sub_zero]
  have hiso : ∀ i, IsTotallyIsotropic d.QW (s i) := fun i v hv => Fl.isotropic i v hv.1
  set G := IsotropicFlag.ofChain hs h0 hiso
  have hMN := isCompl_fixedSub_movedSub_of_isSS x hss
  have hsplitFl := flag_sub_split x hss hFl
  have horthMN := fixedSub_orthogonal_movedSub x
  have hstab : ∀ t ∈ d.torusOf x, t ∈ flagStab Fl → t ∈ flagStab G := fun t ht htF =>
    (IsotropicFlag.mem_flagStab_ofChain_iff hs h0 hiso).2 fun i v hv =>
      ⟨flagStab_mapsTo htF i hv.1, d.specP_mem_movedSub ht hv.2⟩
  have hunip : ∀ v ∈ d.torusOf x, v ∈ flagUnip Fl → v ∈ flagUnip G := by
    intro v hv hvF
    have hbM : ∀ w ∈ fixedSub x, specP d.QW v w = w := fun w hw => hv.2 w hw
    have hbN : ∀ w ∈ movedSub x, specP d.QW v w ∈ movedSub x := fun w hw =>
      d.specP_mem_movedSub hv hw
    have h1 := (mem_flagUnipSO_iff_of_fixes hMN hbM hbN horthMN hsplitFl).1
      (flagUnip_le_flagUnipSO _ hvF)
    have h2 := (isChainUnip_iff_of_fixes hMN hbM horthMN (fun _ => inf_le_right)
      (le_top : movedSub x ≤ ⊤)).2 h1
    refine (IsotropicFlag.mem_flagUnip_ofChain_iff hs h0 hiso).2
      ⟨h2.1, h2.2.1, fun w hw => h2.2.2 w trivial fun y hy => ?_,
        (mem_flagUnip_iff_flagUnipSO.1 hvF).2⟩
    rw [bform_comm]; exact hw y hy
  -- the splitting and the contractor `c = T ^ dim C(W)`
  have hxG : x ∈ flagStab G := hstab x (d.self_mem_torusOf x) hFl
  have hGtop : ∀ w ∈ fixedSub x, ∀ z ∈ G.top, bform d.QW w z = 0 := fun w hw z hz => by
    rw [IsotropicFlag.ofChain_top] at hz
    exact horthMN w hw z hz.2
  have hnd : ∀ w ∈ fixedSub x, (∀ w' ∈ fixedSub x, bform d.QW w w' = 0) → w = 0 :=
    fun w hw h => by
      have h0 : (⟨w, hw⟩ : fixedSub x) = 0 := ((bform _).toDual hx).map_eq_zero_iff.1
        (LinearMap.ext fun w' => by
          change bform (d.QW.comp (fixedSub x).subtype) ⟨w, hw⟩ w' = 0
          rw [bform_comp_subtype]; exact h _ w'.property)
      simpa using congrArg Subtype.val h0
  have hxW : ∀ w ∈ fixedSub x, specP d.QW x w ∈ fixedSub x := fun w hw => by
    rw [show specP d.QW x w = w from (GSpinGGP.mem_fixedSub_iff x w).1 hw]; exact hw
  obtain ⟨ι, _, _, b, wt, hsp, hW0, -, hhom⟩ := exists_flagSplitting_of_orth_of_mem_flagStab
    d.nondeg G (fixedSub x) hGtop hnd hxG (isSemisimple_specP_of_isSS d.QW x hss) hxW
  obtain ⟨τ, hτ0, hτ1⟩ := NormedField.exists_norm_lt_one F
  have hτ : τ ≠ 0 := norm_pos_iff.1 hτ0
  obtain ⟨T, hT⟩ := hsp.exists_cochar_lift d.nondeg hτ
  obtain ⟨σ, hσ⟩ := exists_mul_eq_scalarGSpin_mul_of_isHomog d.nondeg hT
    (fun j i hij => hhom i j hij)
  set N := finrank F (CliffordAlgebra d.QW)
  have hcomm : T ^ N * x = x * T ^ N := pow_finrank_mul_eq_of_mul_eq_scalarGSpin_mul hσ
  have hfix : ∀ w ∈ fixedSub x, specP d.QW (T ^ N) w = w := fun w hw => by
    have := apply_of_isHomog (b := b) (wt := wt)
      (E := (specP d.QW (T ^ N) : (Fin d.m → F) →ₗ[F] (Fin d.m → F)))
      (c := fun k : ℤ => (τ ^ k) ^ N) (fun i => specP_pow_basis b hT N i)
      (fun i hi => hW0 w hw i hi)
    simpa using this
  have hcT : T ^ N ∈ d.torusOf x :=
    ⟨Subgroup.mem_centralizer_singleton_iff.2 hcomm, hfix⟩
  refine ⟨⟨T ^ N, hcT⟩, fun t ht => ?_⟩
  obtain ⟨L, hL⟩ := hsp.exists_tendsto_conj_pow d.nondeg hτ hτ1 hT
    (hstab t t.property (mem_txParabolic.1 ht))
  have hLT : L ∈ d.torusOf x := (isClosed_torusOf x).mem_of_tendsto (hL 1 (flagUnip G).one_mem)
    (Eventually.of_forall fun k => by
      have := ((⟨T ^ N, hcT⟩ : ↥(d.torusOf x)) ^ k * (t * 1) * (⟨T ^ N, hcT⟩ ^ k)⁻¹).property
      simpa using this)
  refine ⟨⟨L, hLT⟩, fun v hv => tendsto_subtype_rng.2 ?_⟩
  simpa using hL v (hunip v v.property hv)

end TxContraction

/-! ## 4. Saturation in `G_x` -/

section Saturation

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)}

/-- **Open, closed, `G_x(F)`-invariant subsets of `G_x(F)` are saturated along `U ∩ G_x`**: for
`P = P_{F_W} × P_{F_V} ∋ diag x`, `p ∈ (P ∩ G_x)(F)` and `u ∈ (U ∩ G_x)(F)`,
`p u ∈ Ω_x ↔ p ∈ Ω_x`.  Write `p = centProd(g', t₁, t₂)`, `u = centProd(u', v₁, v₂)`
(`centProd_mem_whittB_iff`, `exists_centProd_eq_of_mem_whittU`) and contract with
`c = centProd(c', c₁, c₂) ∈ G_x(F)`: `c'` from `exists_tendsto_conj_whittB` for `G'_x`, and
`c₁`, `c₂` contracting `T_x ∩ P_{F_W}`, `T_x ∩ P_{F''_V}` (`exists_tendsto_conj_txParabolic`).  Then
`c^k (p u) c^{-k}` and `c^k p c^{-k}` have the same limit (`IsClopen.mem_iff_of_tendsto`); BP
p. 108, for `G_x`. -/
theorem mul_mem_iff_of_isClopen_conj (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {Ωx : Set ↥d.G}
    (hΩo : IsOpen (Subtype.val ⁻¹' Ωx : Set ↥(Subgroup.centralizer {d.diag x})))
    (hΩc : IsClosed (Subtype.val ⁻¹' Ωx : Set ↥(Subgroup.centralizer {d.diag x})))
    (hΩi : ∀ g : ↥d.G, g * d.diag x = d.diag x * g → ∀ y ∈ Ωx, g * y * g⁻¹ ∈ Ωx)
    {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV} (hP : d.diag x ∈ d.whittB FW FV)
    {p : ↥d.G} (hp : p ∈ d.whittB FW FV ⊓ Subgroup.centralizer {d.diag x})
    {u : ↥d.G} (hu : u ∈ d.whittU FW FV ⊓ Subgroup.centralizer {d.diag x}) :
    p * u ∈ Ωx ↔ p ∈ Ωx := by
  have hpr : p ∈ (d.centProd hx).range := by rw [d.range_centProd hx hss]; exact hp.2
  obtain ⟨q, rfl⟩ := hpr
  obtain ⟨hq1, hq2, hq3⟩ := (centProd_mem_whittB_iff hss hP q).1 hp.1
  obtain ⟨w, hw1, hw2, hw3, rfl⟩ := exists_centProd_eq_of_mem_whittU (hx := hx) hss hP hu.1 hu.2
  obtain ⟨c', hc'⟩ :=
    exists_tendsto_conj_whittB (d.restrictFix x hx) (d.gxFlagW' hx FW) (d.gxFlagV' hx FV)
  obtain ⟨L', hL'⟩ := hc' q.1 hq1
  obtain ⟨c₁, hc₁⟩ := exists_tendsto_conj_txParabolic hx hss FW hP.1
  obtain ⟨L₁, hL₁⟩ := hc₁ q.2.1 (mem_txParabolic.2 hq2)
  obtain ⟨c₂, hc₂⟩ := exists_tendsto_conj_txParabolic hx hss (d.gxFlagT₂ x FV)
    (mem_flagStab_gxFlagT₂ hP.2)
  obtain ⟨L₂, hL₂⟩ := hc₂ q.2.2 (mem_txParabolic.2 hq3)
  set c : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)) := (c', c₁, c₂)
  -- the contraction in `G'_x × T_x × T_x`
  have hlim : ∀ w' : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)),
      w'.1 ∈ (d.restrictFix x hx).whittU (d.gxFlagW' hx FW) (d.gxFlagV' hx FV) →
      w'.2.1 ∈ d.txUnip x FW → w'.2.2 ∈ d.txUnip x (d.gxFlagT₂ x FV) →
      Tendsto (fun k : ℕ => c ^ k * (q * w') * (c ^ k)⁻¹) atTop (𝓝 (L', L₁, L₂)) :=
    fun w' h1 h2 h3 => ((hL' _ h1).prodMk_nhds ((hL₁ _ h2).prodMk_nhds (hL₂ _ h3))).congr
      fun k => rfl
  -- through `centProd`, in `G_x(F)`
  have hcz : ∀ r, d.centProd hx r ∈ Subgroup.centralizer {d.diag x} := fun r => by
    rw [← d.range_centProd hx hss]; exact ⟨r, rfl⟩
  set ψ : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)) →
      ↥(Subgroup.centralizer {d.diag x}) := fun r => ⟨d.centProd hx r, hcz r⟩
  have hψ : Continuous ψ := (d.continuous_centProd hx).subtype_mk _
  have hmem : ∀ (k : ℕ) r, ψ (c ^ k * r * (c ^ k)⁻¹) ∈
      (Subtype.val ⁻¹' Ωx : Set ↥(Subgroup.centralizer {d.diag x})) ↔ d.centProd hx r ∈ Ωx := by
    intro k r
    set g := d.centProd hx (c ^ k)
    have hg : g * d.diag x = d.diag x * g := Subgroup.mem_centralizer_singleton_iff.1 (hcz _)
    have hg' : g⁻¹ * d.diag x = d.diag x * g⁻¹ :=
      Subgroup.mem_centralizer_singleton_iff.1 ((Subgroup.centralizer _).inv_mem (hcz _))
    change d.centProd hx (c ^ k * r * (c ^ k)⁻¹) ∈ Ωx ↔ _
    rw [map_mul, map_mul, map_inv]
    refine ⟨fun h => ?_, hΩi g hg _⟩
    have := hΩi g⁻¹ hg' _ h
    rwa [show g⁻¹ * (g * d.centProd hx r * g⁻¹) * g⁻¹⁻¹ = d.centProd hx r by group] at this
  have key := IsClopen.mem_iff_of_tendsto ⟨hΩc, hΩo⟩ (a := ψ (q * w)) (b := ψ (q * 1))
    ((hψ.tendsto _).comp (hlim w hw1 hw2 hw3))
    ((hψ.tendsto _).comp (hlim 1 (Subgroup.one_mem _) (Subgroup.one_mem _) (Subgroup.one_mem _)))
    (fun k => hmem k _) (fun k => hmem k _)
  change d.centProd hx (q * w) ∈ Ωx ↔ d.centProd hx (q * 1) ∈ Ωx at key
  rwa [mul_one, map_mul] at key

/-- **Good domains at `diag x` are saturated along `U ∩ G_x`**: the hypothesis `hsat` of
`isGxStronglyCuspidal_indicator_prodFn` (`mul_mem_iff_of_isClopen_conj`; only `isOpen`,
`isClosed` and `conj_mem` of `IsGoodDomain` are used). -/
theorem _root_.GSpinGGP.IsGoodDomain.mul_mem_iff_of_mem_whittU [IsUltrametricDist F]
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {Ωx : Set ↥d.G} (hgood : IsGoodDomain d.G d.lie (d.diag x) Ωx) :
    ∀ (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV), d.diag x ∈ d.whittB FW FV →
      ¬ Subgroup.centralizer {d.diag x} ≤ d.whittB FW FV →
      ∀ p ∈ d.whittB FW FV ⊓ Subgroup.centralizer {d.diag x},
        ∀ u ∈ d.whittU FW FV ⊓ Subgroup.centralizer {d.diag x}, p * u ∈ Ωx ↔ p ∈ Ωx :=
  fun _ _ hP _ _ hp _ hu => GGPData.mul_mem_iff_of_isClopen_conj hx hss hgood.isOpen hgood.isClosed
    hgood.conj_mem hP hp hu

end Saturation

/-! ## 5. Strong cuspidality of `1_{Ω_x} · (f' ⊗ f₁ ⊗ f₂)` for good domains -/

section Corollary

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **`1_{Ω_x} · (f' ⊗ f₁ ⊗ f₂)` is strongly cuspidal on `G_x(F)` for every good domain `Ω_x`**
at `diag x`: `isGxStronglyCuspidal_indicator_prodFn` with its saturation hypothesis supplied by
`IsGoodDomain.mul_mem_iff_of_mem_whittU`. -/
theorem isGxStronglyCuspidal_indicator_prodFn_of_isGoodDomain (d : GGPData F)
    {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {Ωx : Set ↥d.G} (hgood : IsGoodDomain d.G d.lie (d.diag x) Ωx)
    {χ' : CentralCharOn (d.restrictFix x hx)} {χW χV : Fˣ →* Circle}
    (hχ : ∀ c₁ c₂ : Fˣ, χ'.toHom ⟨(d.restrictFix x hx).scalarPair c₁ c₂,
      (d.restrictFix x hx).scalarPair_mem_AG c₁ c₂⟩ = χW c₁ * χV c₂)
    {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : f' ∈ ScuspTestFn (d.restrictFix x hx) χ') (h₁ : f₁ ∈ d.TxScuspTestFn x χW)
    (h₂ : f₂ ∈ d.TxScuspTestFn x χV)
    (hφc : HasCompactSupport (Ωx.indicator (d.prodFn hx f' f₁ f₂))) :
    d.IsGxStronglyCuspidal x (Ωx.indicator (d.prodFn hx f' f₁ f₂)) :=
  isGxStronglyCuspidal_indicator_prodFn d hx hxss hgood
    (hgood.mul_mem_iff_of_mem_whittU hx hxss) hχ hf' h₁ h₂ hφc

end Corollary

end GGPData

end GSpinGGP
