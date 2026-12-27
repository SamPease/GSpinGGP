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

Let `G ≤ Aˣ`, `𝔤 ≤ A` be a group and Lie algebra inside a finite-dimensional algebra `A` over a
`p`-adic field `F`, `x ∈ G` semisimple, `𝔤_x` its centralizer in `𝔤`, and `ω ⊆ 𝔤_x` a good
neighbourhood of `0`. For a function `θ : G → ℂ` with conjugation invariance and local germ
expansions at the points `x e^X` (`X ∈ ω`), the function `expDescend G 𝔤_x x ω θ` sending `X` to
`θ(x e^X)` for `X ∈ ω` and `0` otherwise is a Lie quasi-character of `(G_x, 𝔤_x)`
(Waldspurger, Compositio Math. 146 (2010), §4.3, p. 1195; Beuzart-Plessis, Astérisque 418,
Prop. 4.1.1(iv) and (vi), p. 75; Thesis Prop. 4.1.1.1).

The function is Waldspurger's, without the factor `η_x^G(x e^X)^{1/2} j^{G_x}(X)^{1/2}` of
Beuzart-Plessis, which is the constant `D^G(x)^{1/2}` on a good neighbourhood of `0`.

* `lieGrpCentralizer_grpCentralizer_eq`: `Z_{G_x}(X) = G_{x e^X}` when an element commutes with
  `x e^X` iff it commutes with `x` and `X` (`exists_nhds_commute_mul_expA_conj_iff`); the Lie
  algebra form `(𝔤_x)_X = 𝔤_{x e^X}` is `lieCentralizer_lieCentralizer_eq`.
* `expDescend`, `exists_nhds_mul_expA_conj_of`, `exists_nhds_isLieQuasiCharacter_expDescend`: the
  general descent construction and theorem for any `(G, 𝔤)` at a semisimple `x ∈ G`.
* `GGPData.exists_nhds_mul_expA_conj`, `GGPData.descendLie`,
  `GGPData.exists_nhds_isLieQuasiCharacter_descendLie`: specialization to `(d.G, d.lie)`.
* `GGPData.exists_isOrbitMeasure_isJHat_lieCentralizer`,
  `GGPData.exists_isOrbitMeasure_isJHat_lieCentralizer_of_isSS`: the orbit measures and the
  functions `ĵ` exist for the pair `(Z_{G_x}(X), (𝔤_x)_X)`.
-/

noncomputable section

open Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-! ## 1. Centralizers of `x e^X`, and general exponential descent -/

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

section ExpDescend

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
  {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]
  {G H : Subgroup Aˣ} {𝔤 𝔥 : LieSubalgebra F A} {x : Aˣ}

open Classical in
/-- `X ↦ θ(x e^X)` on `ω` (when `x e^X ∈ G`), `0` otherwise. -/
def expDescend (G : Subgroup Aˣ) (𝔥 : LieSubalgebra F A) (x : A) (ω : Set A) (θ : ↥G → ℂ)
    (X : ↥𝔥) : ℂ :=
  if h : (X : A) ∈ ω ∧ ∃ g : ↥G, ((g : Aˣ) : A) = x * expA F (X : A) then θ h.2.choose else 0

theorem expDescend_eq {x : A} {ω : Set A} (θ : ↥G → ℂ) {X : ↥𝔥} (hX : (X : A) ∈ ω) {g : ↥G}
    (hg : ((g : Aˣ) : A) = x * expA F (X : A)) : expDescend G 𝔥 x ω θ X = θ g := by
  have h : (X : A) ∈ ω ∧ ∃ g : ↥G, ((g : Aˣ) : A) = x * expA F (X : A) := ⟨hX, g, hg⟩
  unfold expDescend
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg θ (Subtype.ext (Units.ext (h.2.choose_spec.trans hg.symm)))

theorem expDescend_of_notMem {x : A} {ω : Set A} (θ : ↥G → ℂ) {X : ↥𝔥} (hX : (X : A) ∉ ω) :
    expDescend G 𝔥 x ω θ X = 0 := by
  unfold expDescend
  rw [dite_eq_right_of_eq_false (eq_false fun h => hX h.1)]

/-- **The elements `x e^X`** for `x ∈ G` semisimple and `X ∈ 𝔤_x` conjugate under `G_x` to an
element near `0`: `x e^X ∈ G`, an element commutes with `x e^X` iff it commutes with `x` and `X`,
`x e^X` is semisimple if `X` is, and `e^{X + Z} = e^X e^Z` for `Z` near `0` commuting with `X`. -/
theorem exists_nhds_mul_expA_conj_of (hxG : x ∈ G) (hx : IsSS F (x : A))
    (hconj : ∀ g ∈ G, ∀ X ∈ 𝔤, (g : A) * X * ((g⁻¹ : Aˣ) : A) ∈ 𝔤)
    (hexpG : ∀ᶠ Y in 𝓝 (0 : A), Y ∈ 𝔤 → ∃ k : ↥G, ((k : Aˣ) : A) = expA F Y) :
    ∃ ω₀ ∈ 𝓝 (0 : A), ∀ X ∈ lieCentralizer 𝔤 (x : A),
      (∃ g ∈ grpCentralizer G x, ∃ Y ∈ ω₀, X = (g : A) * Y * ((g⁻¹ : Aˣ) : A)) →
      ∃ y : ↥G, ((y : Aˣ) : A) = (x : A) * expA F X ∧
        (∀ W : A, Commute W ((y : Aˣ) : A) ↔ Commute W (x : A) ∧ Commute W X) ∧
        (IsSS F X → IsSS F ((y : Aˣ) : A)) ∧
        ∀ᶠ Z in 𝓝 (0 : A), Commute X Z → expA F (X + Z) = expA F X * expA F Z := by
  obtain ⟨U₁, hU₁, hcomm⟩ := exists_nhds_commute_mul_expA_conj_iff F hx
  obtain ⟨U₂, hU₂, hss⟩ := exists_nhds_isSS_mul_expA_conj F (A := A)
  obtain ⟨U₃, hU₃, hadd⟩ := exists_nhds_eventually_expA_conj_add F (A := A)
  obtain ⟨U₄, hU₄, hexp⟩ := hexpG.exists_mem
  refine ⟨U₁ ∩ U₂ ∩ (U₃ ∩ U₄), inter_mem (inter_mem hU₁ hU₂) (inter_mem hU₃ hU₄), ?_⟩
  rintro X hX ⟨g, ⟨hgG, hgx⟩, Y, hY, rfl⟩
  obtain ⟨hXl, hxX⟩ := mem_lieCentralizer.mp hX
  have hgx' : Commute (g : A) (x : A) :=
    congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp hgx)
  have hxY : Commute (x : A) Y := by
    have h := (commute_units_conj_iff g _ Y).mp hxX
    rwa [mul_assoc, ← hgx'.eq, ← mul_assoc, Units.inv_mul, one_mul] at h
  have hYl : Y ∈ 𝔤 := by simpa [mul_assoc] using hconj _ (inv_mem hgG) _ hXl
  obtain ⟨k, hk⟩ := hexp Y hY.2.2 hYl
  have hy : (x : A) * expA F ((g : A) * Y * ((g⁻¹ : Aˣ) : A)) =
      ((x * (g * k * g⁻¹) : Aˣ) : A) := by
    rw [expA_units_conj, ← hk]
    simp [mul_assoc]
  refine ⟨⟨x * (g * k * g⁻¹), mul_mem hxG (mul_mem (mul_mem hgG k.property) (inv_mem hgG))⟩,
    hy.symm, ?_, ?_, hadd g Y hY.2.1⟩
  · rw [← hy]; exact hcomm g hgx' Y hY.1.1 hxY
  · rw [← hy]; exact hss _ hx g Y hY.1.2 hxX

/-- **General descent of quasi-characters to `𝔥 = 𝔤_x`** (Waldspurger 2010, §4.3, p. 1195;
Beuzart-Plessis, Astérisque 418, Prop. 4.1.1(iv), (vi), p. 75): for `x ∈ G` semisimple,
`X ↦ θ(x e^X)` on a small `G_x`-invariant clopen `ω ⊆ 𝔤_x` is a Lie quasi-character whenever `θ`
is `G_x`-invariant at the regular `x e^X` and has local expansions at the semisimple `x e^X`. -/
theorem exists_nhds_isLieQuasiCharacter_expDescend (hxG : x ∈ G) (hx : IsSS F (x : A))
    (hconj : ∀ g ∈ G, ∀ X ∈ 𝔤, (g : A) * X * ((g⁻¹ : Aˣ) : A) ∈ 𝔤)
    (hexpG : ∀ᶠ Y in 𝓝 (0 : A), Y ∈ 𝔤 → ∃ k : ↥G, ((k : Aˣ) : A) = expA F Y)
    (hH : H = grpCentralizer G x) (h𝔥 : 𝔥 = lieCentralizer 𝔤 (x : A)) :
    ∃ ω₀ ∈ 𝓝 (0 : A), ∀ ω : Set A,
      IsOpen (Subtype.val ⁻¹' ω : Set ↥𝔥) → IsClosed (Subtype.val ⁻¹' ω : Set ↥𝔥) →
      (∀ g ∈ H, ∀ X ∈ ω, (g : A) * X * ((g⁻¹ : Aˣ) : A) ∈ ω) →
      (∀ X ∈ ω, ∃ g ∈ H, ∃ Y ∈ ω₀, X = (g : A) * Y * ((g⁻¹ : Aˣ) : A)) →
      ∀ (b : LinearMap.BilinForm F A) (ψ : NontrivialAddChar F) (θ : ↥G → ℂ),
        (∀ (g y : ↥G) (X : ↥𝔥), (X : A) ∈ ω → ((y : Aˣ) : A) = (x : A) * expA F (X : A) →
          y ∈ regularSet G 𝔤 → θ (g * y * g⁻¹) = θ y) →
        (∀ (y : ↥G) (X : ↥𝔥), (X : A) ∈ ω → ((y : Aˣ) : A) = (x : A) * expA F (X : A) →
          IsSS F ((y : Aˣ) : A) → ∃ c, HasGermExpansion G 𝔤 b ψ θ y c) →
        IsLieQuasiCharacter H 𝔥 b ψ (expDescend G 𝔥 (x : A) ω θ) := by
  subst hH h𝔥
  obtain ⟨ω₀, hω₀, hloc⟩ := exists_nhds_mul_expA_conj_of hxG hx hconj hexpG
  refine ⟨ω₀, hω₀, fun ω hωo hωc hωinv hsmall b ψ θ hinv hgerm =>
    ⟨fun g hg Y Z hY hZ => ?_, fun X hXss => ?_⟩⟩
  · -- Conjugation invariance under `G_x`
    by_cases hYω : (Y : A) ∈ ω
    · obtain ⟨y, hy, hyc, hys, -⟩ := hloc _ Y.property (hsmall _ hYω)
      have hgx : (g : A) * (x : A) = (x : A) * g :=
        congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp hg.2)
      have hz : (((⟨g, hg.1⟩ * y * ⟨g, hg.1⟩⁻¹ : ↥G) : Aˣ) : A) = (x : A) * expA F (Z : A) := by
        rw [hZ, expA_units_conj]
        simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Units.val_mul, hy, ← mul_assoc, hgx]
      rw [expDescend_eq θ (hZ ▸ hωinv g hg _ hYω) hz, expDescend_eq θ hYω hy]
      exact hinv _ y Y hYω hy ⟨hys hY.2.1, by
        rw [← lieCentralizer_lieCentralizer_eq hyc]; exact hY.2.2⟩
    · have hZω : (Z : A) ∉ ω := fun h => hYω (by
        have := hωinv _ (inv_mem hg) _ h
        rw [hZ] at this
        simpa [mul_assoc] using this)
      rw [expDescend_of_notMem θ hZω, expDescend_of_notMem θ hYω]
  · -- Local germ expansion at semisimple `X ∈ 𝔤_x`
    by_cases hXω : (X : A) ∈ ω
    · obtain ⟨y, hy, hyc, hys, hadd⟩ := hloc _ X.property (hsmall _ hXω)
      have h𝔤 := lieCentralizer_lieCentralizer_eq (𝔤 := 𝔤) hyc
      obtain ⟨c, hcfin, ωy, hωy, hexp⟩ := hgerm y X hXω hy (hys hXss)
      obtain ⟨c', hfin', hsum, -⟩ := exists_coeff_transport ψ b _ _ _ _
        (lieGrpCentralizer_grpCentralizer_eq (G := G) hyc) h𝔤 c
      refine ⟨c', hfin'.mpr hcfin, _,
        inter_mem (inter_mem (eventually_add_mem_of_isOpen hωo hXω) hadd) hωy,
        fun Y ⟨⟨hYω, hYadd⟩, hYy⟩ hY hYr Z hZ => ?_⟩
      obtain ⟨z, hz, -⟩ := hloc _ Z.property (hsmall _ (hYω Z hZ))
      rw [expDescend_eq θ (hYω Z hZ) hz, hsum Y]
      exact hexp Y hYy (h𝔤 ▸ hY) (h𝔤 ▸ hYr) z
        (by rw [hz, hZ, hYadd (mem_lieCentralizer.mp hY).2, hy, mul_assoc])
    · exact ⟨0, hasGermExpansionLie_zero_of_notMem_isClosed hωc
        (fun Z hZ => expDescend_of_notMem θ hZ) hXω⟩

end ExpDescend

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F)

/-- **The elements `x e^X`**, for `x ∈ G(F)` semisimple and `X ∈ 𝔤_x(F)` conjugate under `Z_G(x)(F)`
to an element near `0`: specialization of `exists_nhds_mul_expA_conj_of` to `(d.G, d.lie)`. -/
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
  obtain ⟨ω₀, hω₀, h⟩ := exists_nhds_mul_expA_conj_of x.property hx
    (fun g hg _ hX => d.conj_mem_lie ⟨g, hg⟩ hX) (eventually_expA_mem_G d)
  refine ⟨ω₀, hω₀, fun X hX ⟨g, hgx, Y, hY, hXY⟩ => h X hX
    ⟨g, ⟨g.property, Subgroup.mem_centralizer_singleton_iff.mpr (congrArg Subtype.val hgx)⟩,
      Y, hY, hXY⟩⟩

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

/-! ## 3. The function `θ_{x,ω}` and descent on `(G, 𝔤)` -/

/-- **`θ_{x,ω}`** (Waldspurger 2010, §4.3, p. 1195): the function on `𝔤_x(F)` with
`θ_{x,ω}(X) = θ(x e^X)` for `X ∈ ω` (when `x e^X ∈ G(F)`), `0` otherwise. For `x = 1` this is the
analogue on `𝔤(F)` of `liftLie`, which lives on `𝔤⁰(F)`. The factor
`η_x^G(x e^X)^{1/2} j^{G_x}(X)^{1/2}` of Beuzart-Plessis, Prop 4.1.1(iv) and (vi), equal to the
constant `D^G(x)^{1/2}` on a good neighbourhood, is not included. -/
def descendLie {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
    (d : GGPData F) (x : ↥d.G) (ω : Set d.ambient) (θ : ↥d.G → ℂ)
    (X : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) : ℂ :=
  expDescend d.G (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))
    ((x : d.ambientˣ) : d.ambient) ω θ X

variable {d}

theorem descendLie_eq {x : ↥d.G} {ω : Set d.ambient} (θ : ↥d.G → ℂ)
    {X : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))} (hX : (X : d.ambient) ∈ ω)
    {g : ↥d.G}
    (hg : ((g : d.ambientˣ) : d.ambient) =
      ((x : d.ambientˣ) : d.ambient) * expA F (X : d.ambient)) :
    d.descendLie x ω θ X = θ g :=
  expDescend_eq θ hX hg

theorem descendLie_of_notMem {x : ↥d.G} {ω : Set d.ambient} (θ : ↥d.G → ℂ)
    {X : ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))} (hX : (X : d.ambient) ∉ ω) :
    d.descendLie x ω θ X = 0 :=
  expDescend_of_notMem θ hX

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
  obtain ⟨ω₀, hω₀, h⟩ := exists_nhds_isLieQuasiCharacter_expDescend x.property hx
    (fun g hg _ hX => d.conj_mem_lie ⟨g, hg⟩ hX) (eventually_expA_mem_G d) rfl rfl
  refine ⟨ω₀, hω₀, fun ω ho hc hinv hsmall ψ θ hθ => h ω ho hc
    (fun g hg => hinv ⟨g, hg.1⟩ (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp hg.2)))
    (fun X hX => ?_) _ ψ θ (fun g y _ _ _ => hθ.1 g y) (fun y _ _ _ => hθ.2 y)⟩
  obtain ⟨g, hg, hY⟩ := hsmall X hX
  exact ⟨g, ⟨g.property, Subgroup.mem_centralizer_singleton_iff.mpr (congrArg Subtype.val hg)⟩, hY⟩

end GGPData

end GSpinGGP
