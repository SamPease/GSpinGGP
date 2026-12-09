/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.GSpinExp
import GSpinGGP.Foundations.ExpHaar
import GSpinGGP.Foundations.ConjLocalSurj

/-!
# The `G(F)`-saturation of a good domain is open and closed

For `s ∈ G(F)` and a subset `Ω ⊆ Z_G(s)(F)`, write `Ω^G = {h y h⁻¹ : h ∈ G(F), y ∈ Ω}`.  By
Beuzart-Plessis, Astérisque 418, (3.2.3)–(3.2.4), p. 63, the map `Ω ×^{Z_G(s)(F)} G(F) → G(F)`,
`(y, g) ↦ g⁻¹ y g`, is a local analytic isomorphism onto `Ω^G` when `Ω` is open in `Z_G(s)(F)` and
`η_s^G ≠ 0` on `Ω`; in particular `Ω^G` is open in `G(F)`.

* `isOpen_conjSat_of_descentJac_ne_zero`: `Ω^G` is open, for `Ω` open in `Z_G(s)(F)` with
  `η_s^G ≠ 0` on `Ω` (`eventually_eq_expA_mul_expA_conj`: every element of `G(F)` near `y ∈ Ω`
  is `e^Q (y e^Y) e^{−Q}` with `e^Y ∈ Z_G(s)(F)` near `1`);
* `isClosed_conjSat_of_subset`: if `Ω₀` is a `G`-good domain at `s` with `Ω₀^G` closed, then
  `Ω^G` is closed for every `Z_G(s)(F)`-invariant `Ω ⊆ Ω₀` closed in `Z_G(s)(F)`: by the rigidity
  of `Ω₀`, `Ω^G` is the complement in `Ω₀^G` of the open set `(Ω₀ ∖ Ω)^G`.
-/

noncomputable section

open Filter Topology

namespace GSpinGGP

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F)

/-- The `G(F)`-saturation `Ω^G = {h y h⁻¹ : h ∈ G(F), y ∈ Ω}` of a subset `Ω ⊆ G(F)`. -/
def conjSat (Ω : Set ↥d.G) : Set ↥d.G := {g | ∃ h y, y ∈ Ω ∧ g = h * y * h⁻¹}

variable {d}

/-- Membership in `Ω^G`. -/
theorem mem_conjSat {Ω : Set ↥d.G} {g : ↥d.G} :
    g ∈ d.conjSat Ω ↔ ∃ h y, y ∈ Ω ∧ g = h * y * h⁻¹ := Iff.rfl

/-- `Ω ⊆ Ω^G`. -/
theorem subset_conjSat (Ω : Set ↥d.G) : Ω ⊆ d.conjSat Ω :=
  fun y hy => ⟨1, y, hy, by group⟩

/-- `Ω ↦ Ω^G` is monotone. -/
theorem conjSat_mono {Ω Ω' : Set ↥d.G} (h : Ω ⊆ Ω') : d.conjSat Ω ⊆ d.conjSat Ω' :=
  fun _ ⟨k, y, hy, e⟩ => ⟨k, y, h hy, e⟩

/-- `Ω^G` is invariant under conjugation. -/
theorem conj_mem_conjSat {Ω : Set ↥d.G} {g : ↥d.G} (hg : g ∈ d.conjSat Ω) (k : ↥d.G) :
    k * g * k⁻¹ ∈ d.conjSat Ω := by
  obtain ⟨h, y, hy, rfl⟩ := hg
  exact ⟨k * h, y, hy, by group⟩

variable [IsUltrametricDist F]

/-- **The saturation of an open subset of `Z_G(s)(F)` on which `η_s^G ≠ 0` is open in `G(F)`**
(Beuzart-Plessis, Astérisque 418, (3.2.3)–(3.2.4), p. 63: the Jacobian of
`(y, g) ↦ g⁻¹ y g` at `(y, g)` is `η_s^G(y)`).  The statement holds over every local field; the
binder `[IsUltrametricDist F]` comes from the exponential chart it is proved with
(`eventually_eq_expA_mul_expA_conj`). -/
theorem isOpen_conjSat_of_descentJac_ne_zero {s : ↥d.G} {Ω : Set ↥d.G}
    (hcomm : ∀ y ∈ Ω, y * s = s * y)
    (hΩo : IsOpen (Subtype.val ⁻¹' Ω : Set ↥(Subgroup.centralizer {s})))
    (hη : ∀ y ∈ Ω, descentJac d.lie (s : d.ambientˣ) (y : d.ambientˣ) ≠ 0) :
    IsOpen (d.conjSat Ω) := by
  classical
  have := isTopologicalRing_of_moduleTopology F d.ambient
  set ι : ↥d.G → d.ambient := fun g => ((g : d.ambientˣ) : d.ambient) with hι
  have hιc : Continuous ι := Units.continuous_val.comp continuous_subtypeVal
  -- it suffices to show that `Ω^G` is a neighbourhood of each `y₀ ∈ Ω`
  suffices H : ∀ y₀ ∈ Ω, d.conjSat Ω ∈ 𝓝 y₀ by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨h, y₀, hy₀, rfl⟩
    have hψ : Continuous fun g : ↥d.G => h⁻¹ * g * h :=
      (continuous_const.mul continuous_id).mul continuous_const
    have hmem : (fun g : ↥d.G => h⁻¹ * g * h) ⁻¹' d.conjSat Ω ∈ 𝓝 (h * y₀ * h⁻¹) := by
      refine hψ.continuousAt.preimage_mem_nhds ?_
      simpa [mul_assoc] using H y₀ hy₀
    refine Filter.mem_of_superset hmem fun g hg => ?_
    have := conj_mem_conjSat hg h
    simpa [mul_assoc] using this
  intro y₀ hy₀
  -- `Ω` near `y₀` is cut out of `Z_G(s)(F)` by an open `O` of the ambient algebra
  have hemb : Topology.IsEmbedding (fun c : ↥(Subgroup.centralizer {s}) =>
      (((c : ↥d.G) : d.ambientˣ) : d.ambient)) :=
    ((isEmbedding_units_val F (A := d.ambient)).comp Topology.IsEmbedding.subtypeVal).comp
      Topology.IsEmbedding.subtypeVal
  obtain ⟨O, hOo, hOΩ⟩ := hemb.isInducing.isOpen_iff.mp hΩo
  have hOmem : ∀ c : ↥(Subgroup.centralizer {s}), (((c : ↥d.G) : d.ambientˣ) : d.ambient) ∈ O →
      (c : ↥d.G) ∈ Ω := fun c hc => by
    have : c ∈ (fun c : ↥(Subgroup.centralizer {s}) =>
        (((c : ↥d.G) : d.ambientˣ) : d.ambient)) ⁻¹' O := hc
    rw [hOΩ] at this; exact this
  have hy₀c : y₀ ∈ Subgroup.centralizer {s} :=
    Subgroup.mem_centralizer_singleton_iff.mpr (hcomm y₀ hy₀)
  have hy₀O : ι y₀ ∈ O := by
    have : (⟨y₀, hy₀c⟩ : ↥(Subgroup.centralizer {s})) ∈ (Subtype.val ⁻¹' Ω) := hy₀
    rw [← hOΩ] at this; exact this
  -- the neighbourhood `U` of `0`
  obtain ⟨Ue, hUe, hexp'⟩ := (eventually_expA_mem_G d).exists_mem
  obtain ⟨Ui, hUi, hinv⟩ := expA_mul_expA_neg F (A := d.ambient)
  have hUO : (fun Y : d.ambient => ι y₀ * expA F Y) ⁻¹' O ∈ 𝓝 (0 : d.ambient) := by
    have hc : ContinuousAt (fun Y : d.ambient => ι y₀ * expA F Y) 0 :=
      continuousAt_const.mul (continuousAt_expA_at_zero (F := F))
    refine hc.preimage_mem_nhds ?_
    simpa [expA_zero_eq_one] using hOo.mem_nhds hy₀O
  have hexpG : ∀ᶠ Y in 𝓝 (0 : d.ambient), Y ∈ d.lie →
      ∃ g ∈ d.G, (g : d.ambient) = expA F Y := by
    filter_upwards [eventually_expA_mem_G d] with Y hY hYl
    obtain ⟨g, hg⟩ := hY hYl
    exact ⟨g, g.property, hg⟩
  have hlogG : ∀ᶠ Y in 𝓝 (0 : d.ambient), ∀ g ∈ d.G, (g : d.ambient) = expA F Y → Y ∈ d.lie := by
    filter_upwards [eventually_mem_lie_of_expA_mem d] with Y hY g hg hgY
    exact hY ⟨g, hg⟩ hgY
  have hloc := eventually_eq_expA_mul_expA_conj F hexpG hlogG (x := (s : d.ambientˣ))
    (z := (y₀ : d.ambientˣ)) y₀.property
    (congrArg (fun g : ↥d.G => ((g : d.ambientˣ) : d.ambient)) (hcomm y₀ hy₀))
    (fun X hX => d.conj_mem_lie y₀ hX) (hη y₀ hy₀) (inter_mem (inter_mem hUe hUi) hUO)
  have hloc' : ∀ᶠ g in 𝓝 y₀, ι g ∈ {k | ∀ g ∈ d.G, (g : d.ambient) = k →
      ∃ Q ∈ d.lie, Q ∈ Ue ∩ Ui ∩ (fun Y : d.ambient => ι y₀ * expA F Y) ⁻¹' O ∧
        ∃ Y ∈ d.lie, ((s : d.ambientˣ) : d.ambient) * Y = Y * (s : d.ambientˣ) ∧
          Y ∈ Ue ∩ Ui ∩ (fun Y : d.ambient => ι y₀ * expA F Y) ⁻¹' O ∧
          k = expA F Q * (ι y₀ * expA F Y) * expA F (-Q)} :=
    hιc.continuousAt.preimage_mem_nhds hloc
  filter_upwards [hloc'] with g hg
  obtain ⟨Q, hQl, ⟨⟨hQe, hQi⟩, -⟩, Y, hYl, hYs, ⟨⟨hYe, -⟩, hYO⟩, hgeq⟩ := hg _ g.property rfl
  obtain ⟨gQ, hgQ⟩ := hexp' Q hQe hQl
  obtain ⟨gY, hgY⟩ := hexp' Y hYe hYl
  -- `gY` commutes with `s`
  have hgYs : gY * s = s * gY := by
    apply Subtype.ext; apply Units.ext
    change ι gY * ι s = ι s * ι gY
    rw [show ι gY = expA F Y from hgY]
    exact (commute_expA_of_commute (F := F) (show Commute _ Y from hYs)).eq.symm
  set c : ↥d.G := y₀ * gY with hc
  have hcs : c ∈ Subgroup.centralizer {s} :=
    Subgroup.mem_centralizer_singleton_iff.mpr (show y₀ * gY * s = s * (y₀ * gY) by
      rw [mul_assoc, hgYs, ← mul_assoc, hcomm y₀ hy₀, mul_assoc])
  have hcΩ : c ∈ Ω := hOmem ⟨c, hcs⟩ (by
    change ι (y₀ * gY) ∈ O
    have : ι (y₀ * gY) = ι y₀ * expA F Y := by
      change (((y₀ * gY : ↥d.G) : d.ambientˣ) : d.ambient) = _
      rw [Subgroup.coe_mul, Units.val_mul]; exact congrArg _ hgY
    rw [this]; exact hYO)
  refine ⟨gQ, c, hcΩ, ?_⟩
  apply Subtype.ext; apply Units.ext
  change ι g = ι (gQ * c * gQ⁻¹)
  have hQinv : ι gQ⁻¹ = expA F (-Q) := by
    have h1 : ι gQ * expA F (-Q) = 1 := by rw [show ι gQ = expA F Q from hgQ]; exact hinv Q hQi
    change (((gQ⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient) = _
    rw [Subgroup.coe_inv]
    exact (Units.inv_eq_of_mul_eq_one_right h1 :)
  rw [hgeq]
  change _ = (((gQ * c * gQ⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul]
  change _ = ι gQ * ι c * ι gQ⁻¹
  rw [hQinv, show ι gQ = expA F Q from hgQ]
  congr 2
  change _ = (((y₀ * gY : ↥d.G) : d.ambientˣ) : d.ambient)
  rw [Subgroup.coe_mul, Units.val_mul]; exact congrArg _ hgY.symm

/-- **Saturations of subdomains of a good domain are closed**: if `Ω₀` is a `G`-good domain at
`s` (`IsGoodDomain`) with `Ω₀^G` closed, and `Ω ⊆ Ω₀` is `Z_G(s)(F)`-invariant and closed in
`Z_G(s)(F)`, then `Ω^G` is closed.  By rigidity, `Ω^G` is the complement in `Ω₀^G` of
`(Ω₀ ∖ Ω)^G`, which is open (`isOpen_conjSat_of_descentJac_ne_zero`). -/
theorem isClosed_conjSat_of_subset {s : ↥d.G} {Ω₀ Ω : Set ↥d.G}
    (hΩ₀ : IsGoodDomain d.G d.lie s Ω₀) (hΩ₀c : IsClosed (d.conjSat Ω₀)) (hsub : Ω ⊆ Ω₀)
    (hΩc : IsClosed (Subtype.val ⁻¹' Ω : Set ↥(Subgroup.centralizer {s})))
    (hinv : ∀ g : ↥d.G, g * s = s * g → ∀ y ∈ Ω, g * y * g⁻¹ ∈ Ω) :
    IsClosed (d.conjSat Ω) := by
  have hdiff : IsOpen (d.conjSat (Ω₀ \ Ω)) := by
    refine isOpen_conjSat_of_descentJac_ne_zero (fun y hy => hΩ₀.commute y hy.1) ?_
      (fun y hy => hΩ₀.descentJac_ne_zero y hy.1)
    have : (Subtype.val ⁻¹' (Ω₀ \ Ω) : Set ↥(Subgroup.centralizer {s})) =
        (Subtype.val ⁻¹' Ω₀) \ (Subtype.val ⁻¹' Ω) := rfl
    rw [this]
    exact hΩ₀.isOpen.sdiff hΩc
  have heq : d.conjSat Ω = d.conjSat Ω₀ ∩ (d.conjSat (Ω₀ \ Ω))ᶜ := by
    ext g
    constructor
    · rintro ⟨h, y, hy, rfl⟩
      refine ⟨⟨h, y, hsub hy, rfl⟩, ?_⟩
      rintro ⟨k, w, ⟨hw₀, hwΩ⟩, hk⟩
      -- `(k⁻¹ h) y (k⁻¹ h)⁻¹ = w ∈ Ω₀` forces `k⁻¹ h ∈ Z_G(s)`
      have hconj : (k⁻¹ * h) * y * (k⁻¹ * h)⁻¹ = w := by
        calc (k⁻¹ * h) * y * (k⁻¹ * h)⁻¹ = k⁻¹ * (h * y * h⁻¹) * k := by group
          _ = w := by rw [hk]; group
      have hz := hΩ₀.commute_of_conj_mem (k⁻¹ * h) y (hsub hy) (hconj ▸ hw₀)
      exact hwΩ (hconj ▸ hinv _ hz y hy)
    · rintro ⟨⟨h, y, hy₀, rfl⟩, hn⟩
      by_cases hy : y ∈ Ω
      · exact ⟨h, y, hy, rfl⟩
      · exact absurd ⟨h, y, ⟨hy₀, hy⟩, rfl⟩ hn
  rw [heq]
  exact hΩ₀c.inter hdiff.isClosed_compl

end GGPData

end GSpinGGP
