/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DiagNbhdH
import GSpinGGP.TraceFormula.ExpIntertwine
import GSpinGGP.GGP.Contraction

/-!
# `Ω ∩ H(F) = (A_{G,H}(F) · (Ω_x ∩ H(F)))^{H(F)}`

For `x ∈ GSpin(W)(F)`, a `G`-good domain `Ω_x` at `diag x` stable under `y ↦ diag(y_W)` and
`Ω = A_G(F) · Ω_x^{G(F)}`, `AG_mul_conjSat_inter_H_eq` proves the identity
`Ω ∩ H(F) = (A_{G,H}(F) · (Ω_x ∩ H(F)))^{H(F)}` of Beuzart-Plessis, Astérisque 418, p. 251 (stated
there for `Ω_x` small, "by 11.1.2", (11.1.2) being on p. 234), when `W` is not a hyperbolic plane;
`AG_mul_conjSat_inter_H_eq_centProdSet` is the case of the product domains of
`exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain_diag`.  BP deduces the identity from
(11.1.2), a statement on semisimple classes, with the principle of p. 32 (an invariant open subset
of a completely invariant open set that contains its semisimple elements is all of it).  The proof
here instead contracts `H(F)` onto its diagonal with a cocharacter of the flag `Z_•` lying in
`G_x(F)`.

* `lieH`: `𝔥 = Lie(H) = 𝔥⁰ ⊕ F·(1, 1)`, with the exponential and logarithm of `H(F)` near `1`
  (`eventually_expA_mem_H_of_mem_lieH`, `eventually_mem_lieH_of_expA_mem`), `Ad H(F)`-stable
  (`conj_mem_lieH`), and `η^H ≠ 0` where `η^G ≠ 0` (`descentJac_lieH_ne_zero`);
* `eventually_mem_conjSat_inter_H`: `(Ω_x ∩ H(F))^{H(F)}` is a neighbourhood in `H(F)` of
  `Ω_x ∩ H(F)` (the analogue for `H` of the submersion (3.2.3)–(3.2.4) that BP p. 63 states for
  `G`), and
  `eventually_mem_AGH_mul_conjSat_inter_H`: `(A_{G,H}(F) (Ω_x ∩ H(F)))^{H(F)}` is open in `H(F)`;
* `exists_cochar_commute_incl`: `T ∈ P_V` commuting with `GSpin(W)` with `T^k u T^{-k} → 1` on
  `N`; so `t_k = (1, T^k) ∈ G_x(F)` normalizes `H(F)` (`inr_conj_mem_H`) and
  `t_k g t_k⁻¹ → diag(g_W)` for `g ∈ H(F)` (`tendsto_inr_pow_conj`);
* `AG_mul_conjSat_inter_H_eq`: the identity, for every `r`;
* `mem_of_diag_fst_mem`: an element `g` of `H_x(F)` lies in `Ω_x` when `diag(g_W)` does, and
  `mul_mem_of_fst_eq_one`: `Ω_x ∩ H(F)` is stable under right translation by the elements of
  `H_x(F)` with trivial `W`-component.
-/

noncomputable section

open Filter Topology Pointwise Set CliffordAlgebra

namespace GSpinGGP

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section LieH

variable {F : Type} [NontriviallyNormedField F] [LocalField F] (d : GGPData F)

/-- `φ(X) ∈ 𝔭_V` for `X ∈ gspin(W)` (`φ : C(W) → C(V)`): `ad φ(X)` kills `Z = Wᗮ`, which contains
the flag `Z_•` (`map_even_commute_ι`). -/
theorem map_inl_mem_flagStabLie {X : CliffordAlgebra d.QW} (hX : X ∈ gspin d.QW) :
    CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) X ∈ flagStabLie d.QV d.flag := by
  have hφ := map_mem_gspin_of_isNondeg (QuadraticMap.Isometry.inl d.QW d.QZ) d.nondeg hX
  refine mem_flagStabLie_iff_sub.2 ⟨hφ, fun i v hv => ?_⟩
  have hv1 : v.1 = 0 := (d.span_flag_le _ hv).1
  have hu : ∀ w, QuadraticMap.polar d.QV (QuadraticMap.Isometry.inl d.QW d.QZ w) v = 0 := by
    intro w
    obtain ⟨v₁, v₂⟩ := v
    obtain rfl : v₁ = 0 := hv1
    simp
  have hz := map_even_commute_ι (QuadraticMap.Isometry.inl d.QW d.QZ)
    (by rw [← even_toSubmodule]; exact hX.1) hu
  have h0 : adV d.QV (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) X) v = 0 := by
    apply ι_injective d.QV
    rw [ι_adV hφ, hz, sub_self, map_zero]
  rw [h0]
  exact zero_mem _

/-- **`𝔥 = Lie(H)`** (Thesis §5.2): the `X = (X_W, X_V) ∈ 𝔤 = gspin(W) × gspin(V)` with
`X_V − φ(X_W) ∈ 𝔫 = Lie(N)` (`φ : C(W) → C(V)`).  It is `𝔥⁰ ⊕ F·(1, 1)`, with `𝔥⁰ = lieH0`. -/
def lieH : LieSubalgebra F d.ambient where
  carrier := {X | X ∈ d.lie ∧
    X.2 - CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) X.1 ∈
      flagUnipLie d.QV d.flag}
  add_mem' := by
    rintro X Y ⟨hX, hXn⟩ ⟨hY, hYn⟩
    refine ⟨d.lie.add_mem hX hY, ?_⟩
    have e : (X + Y).2 - CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) (X + Y).1 =
        (X.2 - CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) X.1) +
          (Y.2 - CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) Y.1) := by
      simp only [Prod.snd_add, Prod.fst_add, map_add]; abel
    rw [e]
    exact add_mem hXn hYn
  zero_mem' := ⟨d.lie.zero_mem, by simp⟩
  smul_mem' := by
    rintro c X ⟨hX, hXn⟩
    refine ⟨d.lie.smul_mem c hX, ?_⟩
    have e : (c • X).2 - CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) (c • X).1 =
        c • (X.2 - CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) X.1) := by
      simp only [Prod.smul_snd, Prod.smul_fst, map_smul, smul_sub]
    rw [e]
    exact (flagUnipLie d.QV d.flag).smul_mem c hXn
  lie_mem' := by
    rintro X Y ⟨hX, hXn⟩ ⟨hY, hYn⟩
    refine ⟨d.lie.lie_mem hX hY, ?_⟩
    set φ := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
    have hY2 : Y.2 ∈ flagStabLie d.QV d.flag := by
      have e : Y.2 = φ Y.1 + (Y.2 - φ Y.1) := by abel
      rw [e]
      exact add_mem (d.map_inl_mem_flagStabLie hY.1) (flagUnipLie_le_flagStabLie _ hYn)
    have e : (⁅X, Y⁆ : d.ambient).2 - φ (⁅X, Y⁆ : d.ambient).1 =
        -⁅Y.2, X.2 - φ X.1⁆ + ⁅φ X.1, Y.2 - φ Y.1⁆ := by
      simp only [Ring.lie_def, Prod.snd_sub, Prod.snd_mul, Prod.fst_sub, Prod.fst_mul, map_sub,
        map_mul]
      noncomm_ring
    rw [e]
    exact add_mem (neg_mem (lie_mem_flagUnipLie hY2 hXn))
      (lie_mem_flagUnipLie (d.map_inl_mem_flagStabLie hX.1) hYn)

theorem lieH_le_lie : d.lieH ≤ d.lie := fun _ hX => hX.1

/-- Scalars lie in `𝔤 = gspin(W) × gspin(V)`. -/
theorem algebraMap_mem_lie (t : F) : algebraMap F d.ambient t ∈ d.lie := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact d.lie.smul_mem t ⟨one_mem_gspin d.QW, one_mem_gspin d.QV⟩

variable [IsUltrametricDist F]

/-- **`exp` maps `𝔥` near `0` into `H(F)`** (`eventually_expA_mem_G`,
`mem_H_of_expA_of_sub_mem`). -/
theorem eventually_expA_mem_H_of_mem_lieH :
    ∀ᶠ Y in 𝓝 (0 : d.ambient), Y ∈ d.lieH →
      ∃ g ∈ d.H.map d.G.subtype, (g : d.ambient) = expA F Y := by
  filter_upwards [eventually_expA_mem_G d] with Y hY hYl
  obtain ⟨g, hg⟩ := hY hYl.1
  exact ⟨(g : d.ambientˣ), ⟨g, d.mem_H_of_expA_of_sub_mem hYl.2 hg, rfl⟩, hg⟩

/-- **The logarithm of `H(F)` near `1` lies in `𝔥`** (`eventually_exists_sub_algebraMap_mem_lieH0`:
`Y − (t, t) ∈ 𝔥⁰` for a scalar `t`). -/
theorem eventually_mem_lieH_of_expA_mem :
    ∀ᶠ Y in 𝓝 (0 : d.ambient), ∀ g ∈ d.H.map d.G.subtype, (g : d.ambient) = expA F Y →
      Y ∈ d.lieH := by
  filter_upwards [d.eventually_exists_sub_algebraMap_mem_lieH0] with Y hY g hg hgY
  obtain ⟨h, hh, rfl⟩ := hg
  obtain ⟨t, ht⟩ := hY ⟨h, hh⟩ hgY
  refine ⟨?_, ?_⟩
  · have := d.lie.add_mem (d.lie0_le_lie (d.lieH0_le_lie0 ht)) (d.algebraMap_mem_lie t)
    rwa [sub_add_cancel] at this
  · have e : Y.2 - CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) Y.1 =
        (Y - algebraMap F d.ambient t).2 -
          (d.diagLie (Y - algebraMap F d.ambient t).1).2 := by
      simp only [diagLie, Prod.snd_sub, Prod.fst_sub, map_sub, Prod.algebraMap_apply,
        AlgHom.commutes]
      abel
    rw [e]
    exact ht.2

/-- **`Ad H(F)` preserves `𝔥`** (`conj_mem_of_eventually_expA`). -/
theorem conj_mem_lieH {h : ↥d.G} (hh : h ∈ d.H) {X : d.ambient} (hX : X ∈ d.lieH) :
    ((h : d.ambientˣ) : d.ambient) * X * (((h : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) ∈
      d.lieH :=
  conj_mem_of_eventually_expA F (𝔥 := d.lieH.toSubmodule) d.eventually_expA_mem_H_of_mem_lieH
    d.eventually_mem_lieH_of_expA_mem ⟨h, hh, rfl⟩ hX

/-- **`η_s^H(y) ≠ 0` where `η_s^G(y) ≠ 0`**, for `y ∈ H(F)` commuting with `s`: by
`descentJac_ne_zero_iff`, `η ≠ 0` says that `Y − Ad(y) Y ∈ 𝔤_s` forces `Y ∈ 𝔤_s`, and `𝔥 ⊆ 𝔤`. -/
theorem descentJac_lieH_ne_zero {s y : ↥d.G} (hy : y ∈ d.H) (hys : y * s = s * y)
    (hη : descentJac d.lie (s : d.ambientˣ) (y : d.ambientˣ) ≠ 0) :
    descentJac d.lieH (s : d.ambientˣ) (y : d.ambientˣ) ≠ 0 := by
  have hc : Commute ((y : d.ambientˣ) : d.ambient) ((s : d.ambientˣ) : d.ambient) :=
    congrArg (fun g : ↥d.G => ((g : d.ambientˣ) : d.ambient)) hys
  rw [descentJac_ne_zero_iff (fun X hX => d.conj_mem_lieH hy hX) hc]
  rw [descentJac_ne_zero_iff (fun X hX => d.conj_mem_lie y hX) hc] at hη
  exact fun Y hY => hη Y (d.lieH_le_lie hY)

end LieH

section Open

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable {d : GGPData F}

/-- **`(Ω ∩ H(F))^{H(F)}` is a neighbourhood in `H(F)` of each point of `Ω ∩ H(F)`**, for a
`G`-good domain `Ω` at `s` (the analogue for `H` of Beuzart-Plessis, Astérisque 418,
(3.2.3)–(3.2.4), p. 63, stated there for `G`): every `g ∈ H(F)` near `y₀ ∈ Ω ∩ H(F)` is
`e^Q (y₀ e^Y) e^{−Q}` with `Q ∈ 𝔥`,
`Y ∈ 𝔥_s` small (`eventually_eq_expA_mul_expA_conj` for `H(F)` and `𝔥 = lieH`, where
`η_s^H(y₀) ≠ 0` by `descentJac_lieH_ne_zero`), and `y₀ e^Y ∈ Ω ∩ H(F)`. -/
theorem eventually_mem_conjSat_inter_H {s : ↥d.G} {Ω : Set ↥d.G}
    (hΩ : IsGoodDomain d.G d.lie s Ω) {y₀ : ↥d.G} (hy₀ : y₀ ∈ Ω ∩ (d.H : Set ↥d.G)) :
    ∀ᶠ g in 𝓝 y₀, g ∈ d.H → ∃ h ∈ d.H, ∃ y ∈ Ω ∩ (d.H : Set ↥d.G), g = h * y * h⁻¹ := by
  classical
  have := isTopologicalRing_of_moduleTopology F d.ambient
  set ι : ↥d.G → d.ambient := fun g => ((g : d.ambientˣ) : d.ambient) with hι
  have hιc : Continuous ι := Units.continuous_val.comp continuous_subtypeVal
  -- `Ω` near `y₀` is cut out of `Z_G(s)(F)` by an open `O` of the ambient algebra
  have hemb : Topology.IsEmbedding (fun c : ↥(Subgroup.centralizer {s}) =>
      (((c : ↥d.G) : d.ambientˣ) : d.ambient)) :=
    ((isEmbedding_units_val F (A := d.ambient)).comp Topology.IsEmbedding.subtypeVal).comp
      Topology.IsEmbedding.subtypeVal
  obtain ⟨O, hOo, hOΩ⟩ := hemb.isInducing.isOpen_iff.mp hΩ.isOpen
  have hOmem : ∀ c : ↥(Subgroup.centralizer {s}), (((c : ↥d.G) : d.ambientˣ) : d.ambient) ∈ O →
      (c : ↥d.G) ∈ Ω := fun c hc => by
    have : c ∈ (fun c : ↥(Subgroup.centralizer {s}) =>
        (((c : ↥d.G) : d.ambientˣ) : d.ambient)) ⁻¹' O := hc
    rw [hOΩ] at this; exact this
  have hys : y₀ * s = s * y₀ := hΩ.commute y₀ hy₀.1
  have hy₀c : y₀ ∈ Subgroup.centralizer {s} := Subgroup.mem_centralizer_singleton_iff.mpr hys
  have hy₀O : ι y₀ ∈ O := by
    have : (⟨y₀, hy₀c⟩ : ↥(Subgroup.centralizer {s})) ∈ (Subtype.val ⁻¹' Ω) := hy₀.1
    rw [← hOΩ] at this; exact this
  -- the neighbourhood `U` of `0`
  obtain ⟨Ue, hUe, hexp'⟩ := d.eventually_expA_mem_H_of_mem_lieH.exists_mem
  obtain ⟨Ui, hUi, hinv⟩ := expA_mul_expA_neg F (A := d.ambient)
  have hUO : (fun Y : d.ambient => ι y₀ * expA F Y) ⁻¹' O ∈ 𝓝 (0 : d.ambient) := by
    have hc : ContinuousAt (fun Y : d.ambient => ι y₀ * expA F Y) 0 :=
      continuousAt_const.mul (continuousAt_expA_at_zero (F := F))
    refine hc.preimage_mem_nhds ?_
    simpa [expA_zero_eq_one] using hOo.mem_nhds hy₀O
  have hloc := eventually_eq_expA_mul_expA_conj F d.eventually_expA_mem_H_of_mem_lieH
    d.eventually_mem_lieH_of_expA_mem (x := (s : d.ambientˣ)) (z := (y₀ : d.ambientˣ))
    ⟨y₀, hy₀.2, rfl⟩ (congrArg (fun g : ↥d.G => ((g : d.ambientˣ) : d.ambient)) hys)
    (fun X hX => d.conj_mem_lieH hy₀.2 hX)
    (d.descentJac_lieH_ne_zero hy₀.2 hys (hΩ.descentJac_ne_zero y₀ hy₀.1))
    (inter_mem (inter_mem hUe hUi) hUO)
  filter_upwards [(hιc.tendsto y₀).eventually hloc] with g hg hgH
  obtain ⟨Q, hQl, ⟨⟨hQe, hQi⟩, -⟩, Y, hYl, hYs, ⟨⟨hYe, -⟩, hYO⟩, hgeq⟩ :=
    hg (g : d.ambientˣ) ⟨g, hgH, rfl⟩ rfl
  obtain ⟨_, ⟨gQ, hgQH, rfl⟩, hgQ⟩ := hexp' Q hQe hQl
  obtain ⟨_, ⟨gY, hgYH, rfl⟩, hgY⟩ := hexp' Y hYe hYl
  replace hgQ : ι gQ = expA F Q := hgQ
  replace hgY : ι gY = expA F Y := hgY
  -- `gY` commutes with `s`
  have hgYs : gY * s = s * gY := by
    apply Subtype.ext; apply Units.ext
    change ι gY * ι s = ι s * ι gY
    rw [hgY]
    exact (commute_expA_of_commute (F := F) (show Commute _ Y from hYs)).eq.symm
  set c : ↥d.G := y₀ * gY with hc
  have hcs : c ∈ Subgroup.centralizer {s} :=
    Subgroup.mem_centralizer_singleton_iff.mpr (show y₀ * gY * s = s * (y₀ * gY) by
      rw [mul_assoc, hgYs, ← mul_assoc, hys, mul_assoc])
  have hcι : ι c = ι y₀ * expA F Y := by
    change (((y₀ * gY : ↥d.G) : d.ambientˣ) : d.ambient) = _
    rw [Subgroup.coe_mul, Units.val_mul]; exact congrArg _ hgY
  have hcΩ : c ∈ Ω := hOmem ⟨c, hcs⟩ (by change ι c ∈ O; rw [hcι]; exact hYO)
  refine ⟨gQ, hgQH, c, ⟨hcΩ, d.H.mul_mem hy₀.2 hgYH⟩, ?_⟩
  apply Subtype.ext; apply Units.ext
  change ι g = ι (gQ * c * gQ⁻¹)
  have hQinv : ι gQ⁻¹ = expA F (-Q) := by
    have h1 : ι gQ * expA F (-Q) = 1 := by rw [hgQ]; exact hinv Q hQi
    change (((gQ⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient) = _
    rw [Subgroup.coe_inv]
    exact (Units.inv_eq_of_mul_eq_one_right h1 :)
  rw [hgeq]
  change _ = (((gQ * c * gQ⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul]
  change _ = ι gQ * ι c * ι gQ⁻¹
  rw [hQinv, hgQ, hcι]

end Open

section Cochar

variable {F : Type} [NontriviallyNormedField F] [LocalField F] (d : GGPData F)

/-- **A cocharacter of the flag commuting with `GSpin(W)`** (Thesis §5.2: `GSpin(W)` lies in the
Levi component `M` of `P_V`, `N` is the unipotent radical of `P_V`): there is `T ∈ P_V`
commuting with `GSpin(W)` such that `T^k u T^{-k} → 1` for every `u ∈ N`.  `T` lifts the cocharacter
`λ(τ) : bᵢ ↦ τ^{wtᵢ} bᵢ` (`0 < |τ| < 1`) of a splitting of the flag `Z_•` in which `W` has weight
`0` (`exists_flagSplitting_of_orth`); `P(T)` fixes `W`, so conjugation by `T` fixes the image of
`C(W)` in `C(V)`, which contains `GSpin(W)`. -/
theorem exists_cochar_commute_incl :
    ∃ T : GSpin d.QV, T ∈ flagStab d.flag ∧ (∀ a : GSpin d.QW, T * d.incl a = d.incl a * T) ∧
      ∀ u ∈ d.N, Tendsto (fun k : ℕ => T ^ k * u * (T ^ k)⁻¹) atTop (𝓝 1) := by
  classical
  set Wt : Submodule F d.V := LinearMap.range (LinearMap.inl F (Fin d.m → F) d.Z) with hWtdef
  have hWt : ∀ w ∈ Wt, w.2 = 0 := by rintro _ ⟨w, rfl⟩; rfl
  have horth : ∀ w ∈ Wt, ∀ z ∈ d.flag.top, bform d.QV w z = 0 := by
    intro w hw z hz
    have hz1 : z.1 = 0 := (d.span_flag_le _ hz).1
    simp [hz1, hWt w hw]
  have hnd : ∀ w ∈ Wt, (∀ w' ∈ Wt, bform d.QV w w' = 0) → w = 0 := by
    rintro _ ⟨w, rfl⟩ h
    have hw : w = 0 := (isNondeg_iff d.QW).1 d.nondeg w fun w' => by
      have := h _ ⟨w', rfl⟩
      simpa [bform_prod] using this
    simp [hw]
  obtain ⟨n, _, _, b, wt, hs, hW0, -⟩ :=
    exists_flagSplitting_of_orth d.nondeg_QV d.flag Wt horth hnd
  obtain ⟨τ, hτ0, hτ1⟩ := NormedField.exists_norm_lt_one F
  have hτ : τ ≠ 0 := norm_pos_iff.1 hτ0
  obtain ⟨T, hT⟩ := hs.exists_cochar_lift d.nondeg_QV hτ
  have hTc : (specP d.QV T : d.V →ₗ[F] d.V) = cochar b wt τ :=
    b.ext fun i => by rw [cochar_basis]; exact hT i
  have hrepr : ∀ v i, b.repr (specP d.QV T v) i = τ ^ wt i * b.repr v i := fun v i => by
    have e : specP d.QV T v = cochar b wt τ v := congrArg (fun f : d.V →ₗ[F] d.V => f v) hTc
    rw [e]
    exact repr_cochar τ v i
  -- `P(T)` fixes `W`
  have hfix : ∀ w : Fin d.m → F, specP d.QV T (QuadraticMap.Isometry.inl d.QW d.QZ w) =
      QuadraticMap.Isometry.inl d.QW d.QZ w := by
    intro w
    apply b.repr.injective
    ext i
    rw [hrepr]
    by_cases hi : wt i = 0
    · rw [hi, zpow_zero, one_mul]
    · rw [show b.repr (QuadraticMap.Isometry.inl d.QW d.QZ w) i = 0 from hW0 _ ⟨w, rfl⟩ i hi,
        mul_zero]
  -- conjugation by `T` fixes the image of `C(W)`
  have hconj : ∀ x : CliffordAlgebra d.QW,
      gConj T (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) x) =
        CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) x := by
    intro x
    induction x using CliffordAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes, gConj_algebraMap]
    | ι w => rw [CliffordAlgebra.map_apply_ι, gConj_ι, hfix]
    | mul x y hx hy => rw [map_mul, gConj_mul, hx, hy]
    | add x y hx hy => rw [map_add, gConj_add, hx, hy]
  refine ⟨T, ?_, fun a => ?_, fun u hu =>
    tendsto_conj_pow_of_mem_flagUnip d.nondeg_QV hs hτ hτ1 hT hu⟩
  · refine mem_flagStab_iff.2 fun i v hv => ?_
    rw [d.flag.sub_eq_flagWt, hs.mem_flagWt_iff] at hv ⊢
    intro j hj
    rw [hrepr, hv j hj, mul_zero]
  · have h := hconj ((a : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
    have e : (((d.incl a : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) =
        CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
          ((a : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
      rw [incl, GSpin.coe_map]
    rw [← e] at h
    apply Subtype.ext; apply Units.ext
    simp only [Subgroup.coe_mul, Units.val_mul]
    calc (((T : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) *
          (((d.incl a : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)
        = gConj T (((d.incl a : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) *
          (((T : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) := by
          simp [gConj, mul_assoc]
      _ = _ := by rw [h]

/-- `g = diag(g_W) · (1, n)` with `n = nPart g` (Thesis §5.2). -/
theorem diag_fst_mul_inr_nPart (g : ↥d.G) : d.diag (d.fst g) * d.inr (d.nPart g) = g := by
  apply d.G_ext
  · rw [map_mul, fst_diag]
    exact mul_one _
  · rw [map_mul, snd_diag, snd_inr, nPart, mul_inv_cancel_left]

/-- `(1, S)` commutes with `diag(GSpin(W))` when `S` commutes with `GSpin(W)`. -/
theorem inr_mul_diag {S : GSpin d.QV} (hS : ∀ a, S * d.incl a = d.incl a * S) (a : GSpin d.QW) :
    d.inr S * d.diag a = d.diag a * d.inr S := by
  apply d.G_ext
  · rw [map_mul, map_mul, fst_diag]
    exact (one_mul a).trans (mul_one a).symm
  · rw [map_mul, map_mul, snd_diag, snd_inr]
    exact hS a

/-- Conjugation by `(1, S)`, for `S` commuting with `GSpin(W)`, fixes `g_W` and conjugates the
`N`-part: `(1, S) g (1, S)⁻¹ = diag(g_W) · (1, S n S⁻¹)`. -/
theorem inr_conj_eq {S : GSpin d.QV} (hS : ∀ a, S * d.incl a = d.incl a * S) (g : ↥d.G) :
    d.inr S * g * (d.inr S)⁻¹ = d.diag (d.fst g) * d.inr (S * d.nPart g * S⁻¹) := by
  conv_lhs => rw [← d.diag_fst_mul_inr_nPart g]
  rw [← mul_assoc, d.inr_mul_diag hS, map_mul, map_mul, map_inv]
  group

/-- `(1, S)` normalizes `H(F)` for `S ∈ P_V` commuting with `GSpin(W)`. -/
theorem inr_conj_mem_H {S : GSpin d.QV} (hSP : S ∈ flagStab d.flag)
    (hS : ∀ a, S * d.incl a = d.incl a * S) {g : ↥d.G} (hg : g ∈ d.H) :
    d.inr S * g * (d.inr S)⁻¹ ∈ d.H := by
  rw [d.inr_conj_eq hS]
  refine d.H.mul_mem (d.diag_mem_H _) ?_
  show (d.incl 1)⁻¹ * (S * d.nPart g * S⁻¹) ∈ d.N
  rw [map_one, inv_one, one_mul]
  exact flagUnip_conj hSP hg

/-- **Contraction of `H(F)` onto the diagonal**: for `T` as in `exists_cochar_commute_incl` and
`g ∈ H(F)`, `(1, T^k) g (1, T^k)⁻¹ → diag(g_W)`. -/
theorem tendsto_inr_pow_conj {T : GSpin d.QV} (hT : ∀ a, T * d.incl a = d.incl a * T)
    (hN : ∀ u ∈ d.N, Tendsto (fun k : ℕ => T ^ k * u * (T ^ k)⁻¹) atTop (𝓝 1)) {g : ↥d.G}
    (hg : g ∈ d.H) :
    Tendsto (fun k : ℕ => d.inr (T ^ k) * g * (d.inr (T ^ k))⁻¹) atTop
      (𝓝 (d.diag (d.fst g))) := by
  have hTk : ∀ k : ℕ, ∀ a, T ^ k * d.incl a = d.incl a * T ^ k :=
    fun k a => ((Commute.pow_left (hT a) k)).eq
  simp_rw [d.inr_conj_eq (hTk _)]
  have hc : Continuous fun y : GSpin d.QV => d.pair (1, y) :=
    d.continuous_pair.comp (continuous_const.prodMk continuous_id)
  have := ((hc.tendsto 1).comp (hN _ hg)).const_mul (d.diag (d.fst g))
  have e : d.pair ((1 : GSpin d.QW), (1 : GSpin d.QV)) = 1 := map_one d.pair
  rw [e, mul_one] at this
  exact this

end Cochar

section Assembly

variable {F : Type} [NontriviallyNormedField F] [LocalField F] {d : GGPData F}

/-- **`(A_{G,H}(F) (Ω_x ∩ H(F)))^{H(F)}` is stable under conjugation by `t ∈ G_x(F)` normalizing
`H(F)`**, for `Ω_x` invariant under `G_x(F)` (`A_{G,H}(F)` is central). -/
theorem conj_mem_AGH_mul_conjSat_inter_H [IsUltrametricDist F] {s : ↥d.G} {Ωx : Set ↥d.G}
    (hΩ : IsGoodDomain d.G d.lie s Ωx) {t : ↥d.G} (hts : t * s = s * t)
    (htH : ∀ g ∈ d.H, t * g * t⁻¹ ∈ d.H) {g : ↥d.G}
    (hg : ∃ h ∈ d.H, ∃ c ∈ d.AGH, ∃ y ∈ Ωx ∩ (d.H : Set ↥d.G), g = h * (c * y) * h⁻¹) :
    ∃ h ∈ d.H, ∃ c ∈ d.AGH, ∃ y ∈ Ωx ∩ (d.H : Set ↥d.G), t * g * t⁻¹ = h * (c * y) * h⁻¹ := by
  obtain ⟨h, hh, c, hc, y, hy, rfl⟩ := hg
  have hcz : ∀ k : ↥d.G, k * c = c * k :=
    fun k => Subgroup.mem_center_iff.mp (d.AG_le_center (d.AGH_le_AG hc)) k
  refine ⟨t * h * t⁻¹, htH h hh, c, hc, t * y * t⁻¹,
    ⟨hΩ.conj_mem t hts y hy.1, htH y hy.2⟩, ?_⟩
  calc t * (h * (c * y) * h⁻¹) * t⁻¹ = t * h * (c * y) * h⁻¹ * t⁻¹ := by group
    _ = t * h * (t⁻¹ * (t * c) * y) * h⁻¹ * t⁻¹ := by group
    _ = t * h * t⁻¹ * (c * (t * y * t⁻¹)) * (t * h * t⁻¹)⁻¹ := by rw [hcz t]; group

/-- **`(A_{G,H}(F) (Ω_x ∩ H(F)))^{H(F)}` is open in `H(F)`**, for a `G`-good domain `Ω_x`
(`eventually_mem_conjSat_inter_H`, translated by the central `A_{G,H}(F)` and conjugated by
`H(F)`): it is a neighbourhood in `H(F)` of each of its points. -/
theorem eventually_mem_AGH_mul_conjSat_inter_H [IsUltrametricDist F] {s : ↥d.G}
    {Ωx : Set ↥d.G} (hΩ : IsGoodDomain d.G d.lie s Ωx) {g₀ : ↥d.G}
    (hg₀ : ∃ h ∈ d.H, ∃ c ∈ d.AGH, ∃ y ∈ Ωx ∩ (d.H : Set ↥d.G), g₀ = h * (c * y) * h⁻¹) :
    ∀ᶠ g in 𝓝 g₀, g ∈ d.H →
      ∃ h ∈ d.H, ∃ c ∈ d.AGH, ∃ y ∈ Ωx ∩ (d.H : Set ↥d.G), g = h * (c * y) * h⁻¹ := by
  obtain ⟨h, hh, c, hc, y, hy, rfl⟩ := hg₀
  have hcz : ∀ k : ↥d.G, k * c = c * k :=
    fun k => Subgroup.mem_center_iff.mp (d.AG_le_center (d.AGH_le_AG hc)) k
  have hcH : c ∈ d.H := d.AGH_le_H hc
  set ψ : ↥d.G → ↥d.G := fun g => c⁻¹ * (h⁻¹ * g * h) with hψ
  have hψc : Continuous ψ := continuous_const.mul ((continuous_const.mul continuous_id).mul
    continuous_const)
  have hψ0 : ψ (h * (c * y) * h⁻¹) = y := by simp only [hψ]; group
  have hev := (hψc.tendsto (h * (c * y) * h⁻¹)).eventually
    (hψ0 ▸ eventually_mem_conjSat_inter_H hΩ hy)
  filter_upwards [hev] with g hg hgH
  obtain ⟨k, hk, y', hy', e⟩ := hg (d.H.mul_mem (d.H.inv_mem hcH)
    (d.H.mul_mem (d.H.mul_mem (d.H.inv_mem hh) hgH) hh))
  refine ⟨h * k, d.H.mul_mem hh hk, c, hc, y', hy', ?_⟩
  have e' : g = h * (c * (k * y' * k⁻¹)) * h⁻¹ := by
    rw [← e]; simp only [hψ]; group
  rw [e']
  calc h * (c * (k * y' * k⁻¹)) * h⁻¹ = h * ((c * k) * y') * k⁻¹ * h⁻¹ := by group
    _ = h * k * (c * y') * (h * k)⁻¹ := by rw [← hcz k]; group

/-- **`Ω ∩ H(F) = (A_{G,H}(F) (Ω_x ∩ H(F)))^{H(F)}`** (Beuzart-Plessis, Astérisque 418, p. 251,
"by 11.1.2", for `Ω = A_G(F) Ω_x^{G(F)}` with `A_G(F)` for `GSpin`), when `W` is not a hyperbolic
plane and `Ω_x` is a `G`-good domain at `diag x` stable under `y ↦ diag(y_W)`.  Both hypotheses
on `Ω_x` hold for `Ω_x = centProdSet Ω' Ω''` from
`exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain_diag`
(`IsDiagProductDomain.isGoodDomain` and `diag_fst_mem_centProdSet`).  `⊇` is
`conj_mul_mem_AG_mul_conjSat_inter_H`.  The proof of `⊆` here is by contraction, not by the Jordan
decomposition: for `g ∈ Ω ∩ H(F)` and `T` as in `exists_cochar_commute_incl`, `t_k = (1, T^k)`
lies in `G_x(F)` and normalizes `H(F)`, and `t_k g t_k⁻¹ → diag(g_W)`
(`tendsto_inr_pow_conj`); `diag(g_W)` lies in the right side `S` (`diag_fst_mem_AG_mul_conjSat`),
`S` is open in `H(F)` (`eventually_mem_AGH_mul_conjSat_inter_H`) and stable under `t_k^{±1}`
(`conj_mem_AGH_mul_conjSat_inter_H`), so `g ∈ S`. -/
theorem AG_mul_conjSat_inter_H_eq [IsUltrametricDist F] (hW : ¬ IsHypPlane d.QW)
    {x : ↥(GSpin d.QW)} {Ωx : Set ↥d.G} (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx)
    (hP : ∀ y ∈ Ωx, d.diag (d.fst y) ∈ Ωx) :
    ((d.AG : Set ↥d.G) * d.conjSat Ωx) ∩ (d.H : Set ↥d.G) =
      {g | ∃ h ∈ d.H, ∃ c ∈ d.AGH, ∃ y ∈ Ωx ∩ (d.H : Set ↥d.G), g = h * (c * y) * h⁻¹} := by
  ext g
  constructor
  · rintro ⟨hg, hgH⟩
    obtain ⟨T, hTP, hTc, hTN⟩ := d.exists_cochar_commute_incl
    have hev := (d.tendsto_inr_pow_conj hTc hTN hgH).eventually
      (eventually_mem_AGH_mul_conjSat_inter_H hΩ (diag_fst_mem_AG_mul_conjSat hW hP hg))
    obtain ⟨k, hk⟩ := hev.exists
    have hTk : ∀ a, T ^ k * d.incl a = d.incl a * T ^ k :=
      fun a => (Commute.pow_left (hTc a) k).eq
    have hTk' : ∀ a, (T ^ k)⁻¹ * d.incl a = d.incl a * (T ^ k)⁻¹ :=
      fun a => ((Commute.pow_left (hTc a) k).inv_left).eq
    have hS := hk (d.inr_conj_mem_H ((flagStab d.flag).pow_mem hTP k) hTk hgH)
    have hS' := conj_mem_AGH_mul_conjSat_inter_H hΩ (t := d.inr (T ^ k)⁻¹)
      (d.inr_mul_diag hTk' x)
      (fun g' hg' => d.inr_conj_mem_H ((flagStab d.flag).inv_mem
        ((flagStab d.flag).pow_mem hTP k)) hTk' hg') hS
    simp only [map_inv, inv_inv] at hS'
    simpa [mul_assoc] using hS'
  · rintro ⟨h, hh, c, hc, y, hy, rfl⟩
    exact conj_mul_mem_AG_mul_conjSat_inter_H hh hc hy

end Assembly

section Unipotent

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable {d : GGPData F}

/-- **An element of `H_x(F)` lies in `Ω_x` as soon as its diagonal part does**, for a `G`-good
domain `Ω_x` at `diag x`: for `g ∈ H(F)` commuting with `diag x`, `diag(g_W) ∈ Ω_x` implies
`g ∈ Ω_x`.  With `t_k = (1, T^k)` as in `exists_cochar_commute_incl`, `t_k g t_k⁻¹ ∈ Z_G(diag x)`
tends to `diag(g_W)` (`tendsto_inr_pow_conj`), so lies in `Ω_x` (open in `Z_G(diag x)(F)`) for
`k` large, and `Ω_x` is invariant under `t_k⁻¹ ∈ G_x(F)`. -/
theorem mem_of_diag_fst_mem {x : ↥(GSpin d.QW)} {Ωx : Set ↥d.G}
    (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx) {g : ↥d.G} (hgH : g ∈ d.H)
    (hgx : g * d.diag x = d.diag x * g) (hd : d.diag (d.fst g) ∈ Ωx) : g ∈ Ωx := by
  obtain ⟨T, hTP, hTc, hTN⟩ := d.exists_cochar_commute_incl
  have hTk : ∀ k : ℕ, ∀ a, T ^ k * d.incl a = d.incl a * T ^ k :=
    fun k a => (Commute.pow_left (hTc a) k).eq
  set Z := Subgroup.centralizer {d.diag x}
  have htZ : ∀ k : ℕ, d.inr (T ^ k) ∈ Z := fun k =>
    Subgroup.mem_centralizer_singleton_iff.mpr (d.inr_mul_diag (hTk k) x)
  have hgZ : g ∈ Z := Subgroup.mem_centralizer_singleton_iff.mpr hgx
  have hdZ : d.diag (d.fst g) ∈ Z :=
    Subgroup.mem_centralizer_singleton_iff.mpr (hΩ.commute _ hd)
  have hlim : Tendsto (fun k : ℕ => (⟨d.inr (T ^ k) * g * (d.inr (T ^ k))⁻¹,
      Z.mul_mem (Z.mul_mem (htZ k) hgZ) (Z.inv_mem (htZ k))⟩ : ↥Z)) atTop
      (𝓝 ⟨d.diag (d.fst g), hdZ⟩) :=
    tendsto_subtype_rng.2 (d.tendsto_inr_pow_conj hTc hTN hgH)
  obtain ⟨k, hk⟩ := (hlim.eventually (hΩ.isOpen.mem_nhds (show (⟨d.diag (d.fst g), hdZ⟩ : ↥Z) ∈
    Subtype.val ⁻¹' Ωx from hd))).exists
  have hmem := hΩ.conj_mem (d.inr (T ^ k))⁻¹
    (Subgroup.mem_centralizer_singleton_iff.mp (Z.inv_mem (htZ k))) _ hk
  simpa [mul_assoc] using hmem

/-- **`Ω_x ∩ H_x(F)` is invariant under right translation by the unipotent part of `H_x(F)`**:
for `y ∈ Ω_x ∩ H(F)` and `n ∈ H(F)` commuting with `diag x` with `n_W = 1` (so `n = (1, u)`,
`u ∈ N`), `y n ∈ Ω_x`, when `Ω_x` is a `G`-good domain at `diag x` stable under `y ↦ diag(y_W)`:
`(y n)_W = y_W` (`mem_of_diag_fst_mem`). -/
theorem mul_mem_of_fst_eq_one {x : ↥(GSpin d.QW)} {Ωx : Set ↥d.G}
    (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx) (hP : ∀ y ∈ Ωx, d.diag (d.fst y) ∈ Ωx)
    {y n : ↥d.G} (hy : y ∈ Ωx ∩ (d.H : Set ↥d.G)) (hn : n ∈ d.H)
    (hnx : n * d.diag x = d.diag x * n) (hn1 : d.fst n = 1) : y * n ∈ Ωx := by
  refine mem_of_diag_fst_mem hΩ (d.H.mul_mem hy.2 hn) ?_ ?_
  · rw [mul_assoc, hnx, ← mul_assoc, hΩ.commute y hy.1, mul_assoc]
  · rw [map_mul, hn1, mul_one]
    exact hP y hy.1

end Unipotent

section ProductDomain

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}

/-- **`Ω ∩ H(F) = (A_{G,H}(F) (Ω_x ∩ H(F)))^{H(F)}` for the product domains**
`Ω_x = centProdSet Ω' Ω''` of `exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain_diag`
(Beuzart-Plessis, Astérisque 418, p. 251): `AG_mul_conjSat_inter_H_eq`, with the `G`-goodness from
`IsDiagProductDomain.isGoodDomain` and the stability under `y ↦ diag(y_W)` from
`diag_fst_mem_centProdSet`. -/
theorem AG_mul_conjSat_inter_H_eq_centProdSet (hW : ¬ IsHypPlane d.QW) {N : Set ↥d.G}
    {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (h : d.IsDiagProductDomain hx N N' N'' Ω' Ω'')
    (hP : ∀ g' ∈ Ω', (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g') ∈ Ω') :
    ((d.AG : Set ↥d.G) * d.conjSat (d.centProdSet hx Ω' Ω'')) ∩ (d.H : Set ↥d.G) =
      {g | ∃ h ∈ d.H, ∃ c ∈ d.AGH, ∃ y ∈ d.centProdSet hx Ω' Ω'' ∩ (d.H : Set ↥d.G),
        g = h * (c * y) * h⁻¹} :=
  AG_mul_conjSat_inter_H_eq hW h.isGoodDomain fun _ hy => diag_fst_mem_centProdSet hP hy

/-- **Unipotent translation invariance for the product domains** `Ω_x = centProdSet Ω' Ω''`
(`mul_mem_of_fst_eq_one`). -/
theorem mul_mem_centProdSet_of_fst_eq_one {N : Set ↥d.G}
    {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (h : d.IsDiagProductDomain hx N N' N'' Ω' Ω'')
    (hP : ∀ g' ∈ Ω', (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g') ∈ Ω')
    {y n : ↥d.G} (hy : y ∈ d.centProdSet hx Ω' Ω'' ∩ (d.H : Set ↥d.G)) (hn : n ∈ d.H)
    (hnx : n * d.diag x = d.diag x * n) (hn1 : d.fst n = 1) : y * n ∈ d.centProdSet hx Ω' Ω'' :=
  mul_mem_of_fst_eq_one h.isGoodDomain (fun _ hy' => diag_fst_mem_centProdSet hP hy') hy hn hnx hn1

end ProductDomain

end GGPData

end GSpinGGP
