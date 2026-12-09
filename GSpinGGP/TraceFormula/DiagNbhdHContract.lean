/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DiagNbhdH
import GSpinGGP.TraceFormula.ExpIntertwine
import GSpinGGP.GGP.Contraction

/-!
# `Ω ∩ H(F) = (A_{G,H}(F) · (Ω_x ∩ H(F)))^{H(F)}` by contraction

(module docstring to be written)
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

/-- **`exp` maps `𝔥` near `0` into `H(F)`** (`eventually_expA_mem_G`, `mem_H_of_expA_of_sub_mem`). -/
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
`G`-good domain `Ω` at `s` (Beuzart-Plessis, Astérisque 418, (3.2.3)–(3.2.4), p. 63, for the
group `H`): every `g ∈ H(F)` near `y₀ ∈ Ω ∩ H(F)` is `e^Q (y₀ e^Y) e^{−Q}` with `Q ∈ 𝔥`,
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

end GGPData

end GSpinGGP
