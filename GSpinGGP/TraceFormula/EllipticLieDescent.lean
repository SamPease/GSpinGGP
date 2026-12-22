/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.ExpLocal
import GSpinGGP.Foundations.GSpinExp
import GSpinGGP.TraceFormula.GermTranslate
import GSpinGGP.TraceFormula.JHatCentral
import GSpinGGP.TraceFormula.LieAlgebra

/-!
# Descent of quasi-characters to the Lie algebra of a centralizer

Let `x ∈ G(F)` be semisimple, `𝔤_x` its centralizer in `𝔤(F)`, and `ω ⊆ 𝔤_x(F)` a good
neighbourhood of `0`. For a quasi-character `θ` of `G(F)`, the function
`θ_{x,ω}(X) = θ(x e^X)` for `X ∈ ω`, `0` otherwise, is a quasi-character of `𝔤_x(F)`
(Waldspurger, Compositio Math. 146 (2010), §4.3, p. 1195; Beuzart-Plessis, Astérisque 418,
Prop 4.1.1(iv) and (vi), p. 75; Thesis Prop 4.1.1.1).

The function is Waldspurger's, without the factor `η_x^G(x e^X)^{1/2} j^{G_x}(X)^{1/2}` of
Beuzart-Plessis, which is the constant `D^G(x)^{1/2}` on a good neighbourhood of `0`.

* `lieGrpCentralizer_grpCentralizer_eq`: `Z_{G_x}(X) = G_{x e^X}` when an element commutes with
  `x e^X` iff it commutes with `x` and `X` (`exists_nhds_commute_mul_expA_conj_iff`); the Lie
  algebra form `(𝔤_x)_X = 𝔤_{x e^X}` is `lieCentralizer_lieCentralizer_eq`.
* `GGPData.exists_nhds_mul_expA_conj`: `x e^X ∈ G(F)`, its commutant and its semisimplicity, and
  `e^{X+Z} = e^X e^Z` for `Z` near `0`, for `X ∈ 𝔤_x(F)` conjugate to a small element.
* `GGPData.exists_isOrbitMeasure_isJHat_lieCentralizer`,
  `GGPData.exists_isOrbitMeasure_isJHat_lieCentralizer_of_isSS`: the orbit measures and the
  functions `ĵ` exist for the pair `(Z_{G_x}(X), (𝔤_x)_X)`.
* `GGPData.descendLie`: the function `θ_{x,ω}`.
* `GGPData.exists_nhds_isLieQuasiCharacter_descendLie`: `θ_{x,ω}` is a quasi-character of `𝔤_x(F)`.
-/

noncomputable section

open Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-! ## 1. Centralizers of `x e^X`, and the elements `x e^X` -/

section Centralizers

variable {F : Type*} [Field F] {A : Type*} [Ring A] [Algebra F A]

/-- `Z_{G_x}(X) = G_y` when the commutant of `y` is the intersection of those of `x` and `X`. -/
theorem lieGrpCentralizer_grpCentralizer_eq {G : Subgroup Aˣ} {x y : Aˣ} {X : A}
    (h : ∀ W : A, Commute W (y : A) ↔ Commute W (x : A) ∧ Commute W X) :
    lieGrpCentralizer (grpCentralizer G x) X = grpCentralizer G y := by
  ext u
  change (u ∈ G ∧ u ∈ Subgroup.centralizer {x}) ∧ (u : A) * X = X * u ↔
    u ∈ G ∧ u ∈ Subgroup.centralizer {y}
  have hval : ∀ z : Aˣ, u ∈ Subgroup.centralizer {z} ↔ Commute (u : A) (z : A) := fun z => by
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact Commute.units_val_iff.symm
  rw [hval, hval, h, and_assoc]
  rfl

end Centralizers

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F)

/-- **The elements `x e^X`**, for `x ∈ G(F)` semisimple and `X ∈ 𝔤_x(F)` conjugate under `Z_G(x)(F)`
to an element near `0`: `x e^X ∈ G(F)`; an element commutes with `x e^X` iff it commutes with `x`
and `X`; `x e^X` is semisimple if `X` is; and `e^{X + Z} = e^X e^Z` for `Z` near `0` commuting
with `X`. -/
theorem exists_nhds_mul_expA_conj (x : ↥d.G) (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient),
      ∀ X ∈ lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient),
        (∃ g : ↥d.G, g * x = x * g ∧ ∃ Y ∈ ω₀,
          X = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) →
        ∃ y : ↥d.G,
          ((y : d.ambientˣ) : d.ambient) = ((x : d.ambientˣ) : d.ambient) * expA F X ∧
          (∀ W : d.ambient, Commute W ((y : d.ambientˣ) : d.ambient) ↔
            Commute W ((x : d.ambientˣ) : d.ambient) ∧ Commute W X) ∧
          (IsSS F X → IsSS F ((y : d.ambientˣ) : d.ambient)) ∧
          ∀ᶠ Z in 𝓝 (0 : d.ambient), Commute X Z → expA F (X + Z) = expA F X * expA F Z := by
  obtain ⟨U₁, hU₁, hcomm⟩ := exists_nhds_commute_mul_expA_conj_iff F hx
  obtain ⟨U₂, hU₂, hss⟩ := exists_nhds_isSS_mul_expA_conj F (A := d.ambient)
  obtain ⟨U₃, hU₃, hadd⟩ := exists_nhds_eventually_expA_conj_add F (A := d.ambient)
  obtain ⟨U₄, hU₄, hexp⟩ := (eventually_expA_mem_G d).exists_mem
  refine ⟨U₁ ∩ U₂ ∩ (U₃ ∩ U₄), inter_mem (inter_mem hU₁ hU₂) (inter_mem hU₃ hU₄), ?_⟩
  rintro X hX ⟨g, hgx, Y, hY, rfl⟩
  obtain ⟨hXl, hxX⟩ := mem_lieCentralizer.mp hX
  have hgx' : Commute ((g : d.ambientˣ) : d.ambient) ((x : d.ambientˣ) : d.ambient) :=
    congrArg (fun k : ↥d.G => ((k : d.ambientˣ) : d.ambient)) hgx
  have hxY : Commute ((x : d.ambientˣ) : d.ambient) Y := by
    have h := (commute_units_conj_iff (g : d.ambientˣ) _ Y).mp hxX
    rwa [mul_assoc, ← hgx'.eq, ← mul_assoc, Units.inv_mul, one_mul] at h
  -- `Y = g⁻¹ X g ∈ 𝔤`, so `e^Y ∈ G(F)` and `e^X = g e^Y g⁻¹ ∈ G(F)`
  have hYl : Y ∈ d.lie := by
    have := d.conj_mem_lie g⁻¹ hXl
    simpa [mul_assoc] using this
  obtain ⟨k, hk⟩ := hexp Y hY.2.2 hYl
  have hy : (((x * (g * k * g⁻¹) : ↥d.G) : d.ambientˣ) : d.ambient) =
      ((x : d.ambientˣ) : d.ambient) *
        expA F (((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) := by
    rw [expA_units_conj, ← hk]
    simp [mul_assoc]
  refine ⟨x * (g * k * g⁻¹), hy, ?_, ?_, hadd g Y hY.2.1⟩
  · rw [hy]
    exact hcomm g hgx' Y hY.1.1 hxY
  · rw [hy]
    exact hss _ hx g Y hY.1.2 hxX

/-! ## 2. Orbit measures and `ĵ` on `(𝔤_x)_X` -/

/-- **Orbit measures and `ĵ` exist for `(Z_{G_x}(X), (𝔤_x)_X)`**, `X ∈ 𝔤_x(F)`, when `y ∈ G(F)` is
semisimple with commutant the intersection of those of `x` and `X` (for `y = x e^X`:
`exists_nhds_commute_mul_expA_conj_iff`, `exists_nhds_isSS_mul_expA_conj`): the pair is
`(G_y, 𝔤_y)`, to which Harish-Chandra's theorem applies (`hc_exists_isOrbitMeasure_isJHat`). -/
theorem exists_isOrbitMeasure_isJHat_lieCentralizer (ψ : NontrivialAddChar F) {x y : ↥d.G}
    {X : d.ambient} (hy : IsSS F ((y : d.ambientˣ) : d.ambient))
    (h : ∀ W : d.ambient, Commute W ((y : d.ambientˣ) : d.ambient) ↔
      Commute W ((x : d.ambientˣ) : d.ambient) ∧ Commute W X)
    (O : NilOrbit (lieGrpCentralizer (grpCentralizer d.G (x : d.ambientˣ)) X)
      (lieCentralizer (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) X)) :
    (∃ μ, IsOrbitMeasure (lieGrpCentralizer (grpCentralizer d.G (x : d.ambientˣ)) X)
        (lieCentralizer (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) X) d.bilin ψ O μ) ∧
      ∃ j, IsJHat (lieGrpCentralizer (grpCentralizer d.G (x : d.ambientˣ)) X)
        (lieCentralizer (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) X) d.bilin ψ O j := by
  have hG := (lieGrpCentralizer_grpCentralizer_eq (G := d.G) h)
  have h𝔤 := (lieCentralizer_lieCentralizer_eq (𝔤 := d.lie) h)
  exact (exists_isOrbitMeasure_nilOrbitCongr_iff hG h𝔤 d.bilin ψ O).mp
    (hc_exists_isOrbitMeasure_isJHat d ψ y hy _)

/-- **Orbit measures and `ĵ` exist for `(Z_{G_x}(X), (𝔤_x)_X)`**, `x ∈ G(F)` and `X ∈ 𝔤_x(F)`
semisimple: `exists_isOrbitMeasure_isJHat_lieCentralizer` for `y = x e^{tX}`, `t ≠ 0` small. -/
theorem exists_isOrbitMeasure_isJHat_lieCentralizer_of_isSS (ψ : NontrivialAddChar F) {x : ↥d.G}
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) {X : d.ambient}
    (hX : X ∈ lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) (hss : IsSS F X)
    (O : NilOrbit (lieGrpCentralizer (grpCentralizer d.G (x : d.ambientˣ)) X)
      (lieCentralizer (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) X)) :
    (∃ μ, IsOrbitMeasure (lieGrpCentralizer (grpCentralizer d.G (x : d.ambientˣ)) X)
        (lieCentralizer (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) X) d.bilin ψ O μ) ∧
      ∃ j, IsJHat (lieGrpCentralizer (grpCentralizer d.G (x : d.ambientˣ)) X)
        (lieCentralizer (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) X) d.bilin ψ O j := by
  have := IsModuleTopology.toContinuousSMul F d.ambient
  obtain ⟨ω₀, hω₀, h⟩ := d.exists_nhds_mul_expA_conj x hx
  have ht : Tendsto (fun t : F => t • X) (𝓝[≠] 0) (𝓝 0) :=
    ((continuous_id.smul continuous_const).tendsto' (0 : F) (0 : d.ambient)
      (zero_smul F X)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, htω, ht0⟩ := ((ht.eventually hω₀).and self_mem_nhdsWithin).exists
  obtain ⟨y, -, hyc, hys, -⟩ := h (t • X) (LieSubalgebra.smul_mem _ t hX)
    ⟨1, by simp, t • X, htω, by simp⟩
  refine d.exists_isOrbitMeasure_isJHat_lieCentralizer ψ (hys (isSS_smul t hss))
    (fun W => (hyc W).trans (and_congr_right fun _ => ⟨fun hW => ?_, fun hW => hW.smul_right t⟩)) O
  have hW' : W * (t • X) = (t • X) * W := hW.eq
  rw [mul_smul_comm, smul_mul_assoc] at hW'
  exact smul_right_injective _ ht0 hW'

/-! ## 3. The function `θ_{x,ω}` -/

open Classical in
/-- **`θ_{x,ω}`** (Waldspurger 2010, §4.3, p. 1195): the function on `𝔤_x(F)` with
`θ_{x,ω}(X) = θ(x e^X)` for `X ∈ ω` (when `x e^X ∈ G(F)`), `0` otherwise. For `x = 1` this is the
analogue on `𝔤(F)` of `liftLie`, which lives on `𝔤⁰(F)`. The factor
`η_x^G(x e^X)^{1/2} j^{G_x}(X)^{1/2}` of Beuzart-Plessis, Prop 4.1.1(iv) and (vi), equal to the
constant `D^G(x)^{1/2}` on a good neighbourhood, is not included. -/
def descendLie {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
    (d : GGPData F) (x : ↥d.G) (ω : Set d.ambient) (θ : ↥d.G → ℂ)
    (X : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) : ℂ :=
  if h : (X : d.ambient) ∈ ω ∧ ∃ g : ↥d.G,
      ((g : d.ambientˣ) : d.ambient) = ((x : d.ambientˣ) : d.ambient) * expA F (X : d.ambient)
  then θ h.2.choose else 0

variable {d}

theorem descendLie_eq {x : ↥d.G} {ω : Set d.ambient} (θ : ↥d.G → ℂ)
    {X : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))} (hX : (X : d.ambient) ∈ ω)
    {g : ↥d.G}
    (hg : ((g : d.ambientˣ) : d.ambient) =
      ((x : d.ambientˣ) : d.ambient) * expA F (X : d.ambient)) :
    d.descendLie x ω θ X = θ g := by
  have h : (X : d.ambient) ∈ ω ∧ ∃ g : ↥d.G, ((g : d.ambientˣ) : d.ambient) =
      ((x : d.ambientˣ) : d.ambient) * expA F (X : d.ambient) := ⟨hX, g, hg⟩
  unfold descendLie
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg θ (Subtype.ext (Units.ext (h.2.choose_spec.trans hg.symm)))

theorem descendLie_of_notMem {x : ↥d.G} {ω : Set d.ambient} (θ : ↥d.G → ℂ)
    {X : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))} (hX : (X : d.ambient) ∉ ω) :
    d.descendLie x ω θ X = 0 := by
  unfold descendLie
  rw [dite_eq_right_of_eq_false (eq_false (fun h => hX h.1))]

/-! ## 4. Descent of quasi-characters -/

/-- `θ_{x,ω}(g X g⁻¹) = θ_{x,ω}(X)` for `g ∈ Z_G(x)(F)`, `ω` invariant under `Z_G(x)(F)`, and `θ`
invariant at `x e^X ∈ G(F)` when `X ∈ ω`. -/
theorem descendLie_conj {x : ↥d.G} {ω : Set d.ambient}
    (hωinv : ∀ g : ↥d.G, g * x = x * g → ∀ X ∈ ω,
      ((g : d.ambientˣ) : d.ambient) * X * ((g⁻¹ : d.ambientˣ) : d.ambient) ∈ ω)
    {θ : ↥d.G → ℂ} {g : ↥d.G} (hg : g * x = x * g)
    {Y Z : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))}
    (hZ : (Z : d.ambient) =
      ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient))
    (hθ : (Y : d.ambient) ∈ ω → ∃ y : ↥d.G, ((y : d.ambientˣ) : d.ambient) =
      ((x : d.ambientˣ) : d.ambient) * expA F (Y : d.ambient) ∧ θ (g * y * g⁻¹) = θ y) :
    d.descendLie x ω θ Z = d.descendLie x ω θ Y := by
  by_cases hYω : (Y : d.ambient) ∈ ω
  · have hZω : (Z : d.ambient) ∈ ω := by rw [hZ]; exact hωinv g hg _ hYω
    obtain ⟨y, hy, hyθ⟩ := hθ hYω
    -- `x e^{g Y g⁻¹} = g (x e^Y) g⁻¹`
    have hz : (((g * y * g⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient) =
        ((x : d.ambientˣ) : d.ambient) * expA F (Z : d.ambient) := by
      have hgx : ((g : d.ambientˣ) : d.ambient) * ((x : d.ambientˣ) : d.ambient) =
          ((x : d.ambientˣ) : d.ambient) * ((g : d.ambientˣ) : d.ambient) :=
        congrArg (fun k : ↥d.G => ((k : d.ambientˣ) : d.ambient)) hg
      rw [hZ, expA_units_conj]
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Units.val_mul, hy, ← mul_assoc, hgx]
    rw [descendLie_eq θ hZω hz, descendLie_eq θ hYω hy, hyθ]
  · have hZω : (Z : d.ambient) ∉ ω := fun h => hYω (by
      have := hωinv _ (Commute.inv_left (show Commute g x from hg)).eq _ h
      rw [hZ] at this
      simpa [mul_assoc] using this)
    rw [descendLie_of_notMem θ hZω, descendLie_of_notMem θ hYω]

/-- **The expansion of `θ_{x,ω}` at `X ∈ ω`**, `ω` open: that of `θ` at `y = x e^X`, transported
along `(𝔤_x)_X = 𝔤_y`, when the commutant of `y` is the intersection of those of `x` and `X` and
`e^{X + Z} = e^X e^Z` for `Z` near `0` commuting with `X`. -/
theorem exists_hasGermExpansionLie_descendLie {x y : ↥d.G} {ω : Set d.ambient}
    (hωo : IsOpen
      (Subtype.val ⁻¹' ω : Set ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))))
    (hωG : ∀ Z : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)), (Z : d.ambient) ∈ ω →
      ∃ z : ↥d.G, ((z : d.ambientˣ) : d.ambient) =
        ((x : d.ambientˣ) : d.ambient) * expA F (Z : d.ambient))
    {X : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))} (hXω : (X : d.ambient) ∈ ω)
    (hy : ((y : d.ambientˣ) : d.ambient) =
      ((x : d.ambientˣ) : d.ambient) * expA F (X : d.ambient))
    (hyc : ∀ W : d.ambient, Commute W ((y : d.ambientˣ) : d.ambient) ↔
      Commute W ((x : d.ambientˣ) : d.ambient) ∧ Commute W (X : d.ambient))
    (hadd : ∀ᶠ Z in 𝓝 (0 : d.ambient), Commute (X : d.ambient) Z →
      expA F ((X : d.ambient) + Z) = expA F (X : d.ambient) * expA F Z)
    {ψ : NontrivialAddChar F} {θ : ↥d.G → ℂ}
    (hθ : ∃ c, HasGermExpansion d.G d.lie d.bilin ψ θ y c) :
    ∃ c, HasGermExpansionLie (grpCentralizer d.G (x : d.ambientˣ))
      (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) d.bilin ψ
      (d.descendLie x ω θ) (X : d.ambient) c := by
  have hG := lieGrpCentralizer_grpCentralizer_eq (G := d.G) hyc
  have h𝔤 := lieCentralizer_lieCentralizer_eq (𝔤 := d.lie) hyc
  obtain ⟨c, hcfin, ωy, hωy, hexp⟩ := hθ
  obtain ⟨c', hfin', hsum, -⟩ := exists_coeff_transport ψ d.bilin _ _ _ _ hG h𝔤 c
  refine ⟨c', hfin'.mpr hcfin, _,
    inter_mem (inter_mem (eventually_add_mem_of_isOpen hωo hXω) hadd) hωy,
    fun Y ⟨⟨hYω, hYadd⟩, hYy⟩ hY hYr Z hZ => ?_⟩
  have hZω : (Z : d.ambient) ∈ ω := hYω Z hZ
  obtain ⟨z, hz⟩ := hωG Z hZω
  have hzy : ((z : d.ambientˣ) : d.ambient) = ((y : d.ambientˣ) : d.ambient) * expA F Y := by
    rw [hz, hZ, hYadd (mem_lieCentralizer.mp hY).2, hy, mul_assoc]
  rw [descendLie_eq θ hZω hz, hsum Y]
  exact hexp Y hYy (h𝔤 ▸ hY) (h𝔤 ▸ hYr) z hzy

variable (d)

/-- **Descent of quasi-characters to `𝔤_x(F)`** (Waldspurger 2010, §4.3, p. 1195: for a good
neighbourhood `ω` of `0` in `𝔤_x(F)`, "`θ_{x,ω}` est un quasi-caractère de `𝔤_x(F)`";
Beuzart-Plessis, Astérisque 418, Prop 4.1.1(iv) and (vi), p. 75; Thesis Prop 4.1.1.1). For
`x ∈ G(F)` semisimple there is a neighbourhood `ω₀` of `0` such that, for every `ω` with
`ω ∩ 𝔤_x(F)` open and closed in `𝔤_x(F)`, invariant under `Z_G(x)(F)` and contained in
`ω₀^{Z_G(x)(F)}`, and every quasi-character `θ` of `G(F)`, the function `θ_{x,ω}` (`descendLie`,
Waldspurger's function, without the Jacobian factor of Beuzart-Plessis) is a quasi-character of
`𝔤_x(F)`. The hypotheses on `ω` are among the conclusions of `waldspurger_goodNbhd` for `ω₀`. -/
theorem exists_nhds_isLieQuasiCharacter_descendLie (x : ↥d.G)
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ ω : Set d.ambient,
      IsOpen (Subtype.val ⁻¹' ω : Set ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) →
      IsClosed (Subtype.val ⁻¹' ω : Set ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) →
      (∀ g : ↥d.G, g * x = x * g → ∀ X ∈ ω,
        ((g : d.ambientˣ) : d.ambient) * X * ((g⁻¹ : d.ambientˣ) : d.ambient) ∈ ω) →
      (∀ X ∈ ω, ∃ g : ↥d.G, g * x = x * g ∧ ∃ Y ∈ ω₀,
        X = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) →
      ∀ (ψ : NontrivialAddChar F) (θ : ↥d.G → ℂ), IsQuasiCharacter d.G d.lie d.bilin ψ θ →
        IsLieQuasiCharacter (grpCentralizer d.G (x : d.ambientˣ))
          (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) d.bilin ψ
          (d.descendLie x ω θ) := by
  obtain ⟨ω₀, hω₀, hloc⟩ := d.exists_nhds_mul_expA_conj x hx
  refine ⟨ω₀, hω₀, fun ω hωo hωc hωinv hsmall ψ θ hθ =>
    ⟨fun g hg Y Z hY hZ => ?_, fun X hXss => ?_⟩⟩
  · -- invariance under `Z_G(x)(F)`: `x e^Y` is regular for `Y ∈ ω` regular
    obtain ⟨hgG, hgx⟩ := hg
    refine descendLie_conj (g := ⟨g, hgG⟩) hωinv
      (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp hgx)) hZ fun hYω => ?_
    obtain ⟨y, hy, hyc, hys, -⟩ := hloc _ Y.property (hsmall _ hYω)
    refine ⟨y, hy, hθ.1 _ y ⟨hys hY.2.1, ?_⟩⟩
    rw [← lieCentralizer_lieCentralizer_eq hyc]
    exact hY.2.2
  · by_cases hXω : (X : d.ambient) ∈ ω
    · obtain ⟨y, hy, hyc, hys, hadd⟩ := hloc _ X.property (hsmall _ hXω)
      exact exists_hasGermExpansionLie_descendLie hωo
        (fun Z hZ => (hloc _ Z.property (hsmall _ hZ)).imp fun _ h => h.1) hXω hy hyc hadd
        (hθ.2 y (hys hXss))
    · -- off the closed set `ω` the zero expansion works
      exact ⟨0, hasGermExpansionLie_zero_of_notMem_isClosed hωc
        (fun Z hZ => descendLie_of_notMem θ hZ) hXω⟩

end GGPData

end GSpinGGP
