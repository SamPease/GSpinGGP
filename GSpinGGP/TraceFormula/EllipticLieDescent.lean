/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GoodNhdClopen
import GSpinGGP.TraceFormula.LieAlgebra

/-!
# Descent of quasi-characters to the Lie algebra of a centralizer

Let `x ∈ G(F)` be semisimple, `𝔤_x` its centralizer in `𝔤(F)`, and `ω ⊆ 𝔤_x(F)` a good
neighbourhood of `0`. For a quasi-character `θ` of `G(F)`, the function
`θ_{x,ω}(X) = θ(x e^X)` for `X ∈ ω`, `0` otherwise, is a quasi-character of `𝔤_x(F)`
(Waldspurger, Compositio Math. 146 (2010), §4.3, p. 1195; Beuzart-Plessis, Astérisque 418,
Prop 4.1.1(iv) and (vi), p. 75; Thesis §4.1.1, the proposition recalled from BP).

* `exists_nhds_commute_mul_expA_conj_iff`: for `X ∈ 𝔤_x` small up to conjugation by the centralizer
  of `x`, an element commutes with `x e^X` iff it commutes with `x` and with `X`.
* `lieCentralizer_lieCentralizer_eq`, `lieGrpCentralizer_grpCentralizer_eq`: hence
  `(𝔤_x)_X = 𝔤_{x e^X}` and `Z_{G_x}(X) = G_{x e^X}`.
* `GGPData.exists_isOrbitMeasure_isJHat_lieCentralizer`: the orbit measures and the functions `ĵ`
  exist for the pair `(Z_{G_x}(X), (𝔤_x)_X)`.
* `GGPData.descendLie`: the function `θ_{x,ω}`.
* `GGPData.exists_nhds_isLieQuasiCharacter_descendLie`: `θ_{x,ω}` is a quasi-character of `𝔤_x(F)`.
-/

noncomputable section

open Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-! ## 1. Centralizers of `x e^X` -/

section General

variable {F : Type*} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
  {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [TopologicalSpace A] [IsModuleTopology F A]

/-- **The commutant of `x e^X`** is the intersection of those of `x` and `X`, for `x` a semisimple
unit and `X = u Y u⁻¹` with `Y` near `0` commuting with `x` and `u` commuting with `x`
(Waldspurger 2010, §3.1, conditions on a good neighbourhood). For `u = 1` this combines
`exists_nhds_commute_of_commute_mul_expA` and `exists_nhds_commute_of_commute_expA`; in general
`x e^X = u (x e^Y) u⁻¹`. -/
theorem exists_nhds_commute_mul_expA_conj_iff {x : Aˣ} (hx : IsSS F (x : A)) :
    ∃ U ∈ 𝓝 (0 : A), ∀ u : Aˣ, Commute (u : A) (x : A) → ∀ Y ∈ U, Commute (x : A) Y →
      ∀ W : A, Commute W ((x : A) * expA F ((u : A) * Y * ((u⁻¹ : Aˣ) : A))) ↔
        Commute W (x : A) ∧ Commute W ((u : A) * Y * ((u⁻¹ : Aˣ) : A)) := by
  obtain ⟨U₁, hU₁, h₁⟩ := exists_nhds_commute_of_commute_mul_expA F hx
  obtain ⟨U₂, hU₂, h₂⟩ := exists_nhds_commute_of_commute_expA F (A := A)
  refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, fun u hu Y hY hxY W => ⟨fun hW => ?_, fun hW =>
    hW.1.mul_right (commute_expA_of_commute hW.2)⟩⟩
  -- `x = u x u⁻¹`, so `x e^X = u (x e^Y) u⁻¹`
  have hxu : (x : A) = (u : A) * x * ((u⁻¹ : Aˣ) : A) := by
    rw [hu.eq, mul_assoc, Units.mul_inv, mul_one]
  have hprod : (x : A) * expA F ((u : A) * Y * ((u⁻¹ : Aˣ) : A)) =
      (u : A) * ((x : A) * expA F Y) * ((u⁻¹ : Aˣ) : A) := by
    rw [expA_units_conj]
    simp only [← mul_assoc]
    rw [hu.eq]
  rw [hprod, commute_units_conj_iff] at hW
  have hWx := h₁ Y hY.1 hxY _ hW
  have hWe : Commute (((u⁻¹ : Aˣ) : A) * W * (u : A)) (expA F Y) := by
    refine x.isUnit.mul_left_cancel ?_
    rw [← mul_assoc, ← hWx.eq, mul_assoc, hW.eq, mul_assoc]
  refine ⟨?_, (commute_units_conj_iff u _ _).mpr (h₂ Y hY.2 _ hWe)⟩
  rw [hxu]
  exact (commute_units_conj_iff u _ _).mpr hWx

/-- **`x e^X` is semisimple** for `x` semisimple and `X` semisimple, commuting with `x` and
conjugate to an element near `0` (`exists_nhds_isSS_expA`, `isSS_mul_of_commute`). -/
theorem exists_nhds_isSS_mul_expA_conj :
    ∃ U ∈ 𝓝 (0 : A), ∀ x : A, IsSS F x → ∀ u : Aˣ, ∀ Y ∈ U,
      Commute x ((u : A) * Y * ((u⁻¹ : Aˣ) : A)) → IsSS F ((u : A) * Y * ((u⁻¹ : Aˣ) : A)) →
        IsSS F (x * expA F ((u : A) * Y * ((u⁻¹ : Aˣ) : A))) := by
  obtain ⟨U, hU, h⟩ := exists_nhds_isSS_expA F (A := A)
  refine ⟨U, hU, fun x hx u Y hY hxX hX =>
    isSS_mul_of_commute (commute_expA_of_commute hxX) hx ?_⟩
  rw [expA_units_conj]
  exact (isSS_units_conj u _).mpr (h Y hY ((isSS_units_conj u Y).mp hX))

/-- **`e^{X + Z} = e^X e^Z`** for `X` conjugate to an element near `0` and `Z` commuting with `X`,
near `0` depending on the conjugating element (`expA_add_of_commute`). -/
theorem exists_nhds_eventually_expA_conj_add :
    ∃ U ∈ 𝓝 (0 : A), ∀ u : Aˣ, ∀ Y ∈ U, ∀ᶠ Z in 𝓝 (0 : A),
      Commute ((u : A) * Y * ((u⁻¹ : Aˣ) : A)) Z →
        expA F ((u : A) * Y * ((u⁻¹ : Aˣ) : A) + Z) =
          expA F ((u : A) * Y * ((u⁻¹ : Aˣ) : A)) * expA F Z := by
  let _ := isTopologicalRing_of_moduleTopology F A
  obtain ⟨U, hU, hadd⟩ := expA_add_of_commute F (A := A)
  refine ⟨U, hU, fun u Y hY => ?_⟩
  have hcont : Continuous fun Z : A => ((u⁻¹ : Aˣ) : A) * Z * (u : A) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hev : ∀ᶠ Z in 𝓝 (0 : A), ((u⁻¹ : Aˣ) : A) * Z * (u : A) ∈ U :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hU)
  filter_upwards [hev] with Z hZU hcomm
  set Z' := ((u⁻¹ : Aˣ) : A) * Z * (u : A)
  have hZ : Z = (u : A) * Z' * ((u⁻¹ : Aˣ) : A) := by simp [Z', mul_assoc]
  have hc : Commute Y Z' := by
    have h := (commute_units_conj_iff u _ _).mp hcomm.symm
    exact h.symm
  have hs : (u : A) * Y * ((u⁻¹ : Aˣ) : A) + Z = (u : A) * (Y + Z') * ((u⁻¹ : Aˣ) : A) := by
    rw [mul_add, add_mul, ← hZ]
  rw [hs, expA_units_conj, hadd Y hY Z' hZU hc, hZ, expA_units_conj, expA_units_conj]
  simp [mul_assoc]

end General

section Centralizers

variable {F : Type*} [Field F] {A : Type*} [Ring A] [Algebra F A]

/-- `(𝔤_x)_X = 𝔤_y` when the commutant of `y` is the intersection of those of `x` and `X`
(for `y = x e^X`: `exists_nhds_commute_mul_expA_conj_iff`). -/
theorem lieCentralizer_lieCentralizer_eq {𝔤 : LieSubalgebra F A} {x X y : A}
    (h : ∀ W : A, Commute W y ↔ Commute W x ∧ Commute W X) :
    lieCentralizer (lieCentralizer 𝔤 x) X = lieCentralizer 𝔤 y := by
  ext W
  simp only [mem_lieCentralizer]
  constructor
  · rintro ⟨⟨hW, hWx⟩, hWX⟩
    exact ⟨hW, ((h W).mpr ⟨Commute.symm hWx, Commute.symm hWX⟩).symm.eq⟩
  · rintro ⟨hW, hWy⟩
    obtain ⟨hWx, hWX⟩ := (h W).mp (Commute.symm hWy)
    exact ⟨⟨hW, hWx.symm.eq⟩, hWX.symm.eq⟩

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

/-! ## 3. The function `θ_{x,ω}` -/

open Classical in
/-- **`θ_{x,ω}`** (Waldspurger 2010, §4.3, p. 1195): the function on `𝔤_x(F)` with
`θ_{x,ω}(X) = θ(x e^X)` for `X ∈ ω` (when `x e^X ∈ G(F)`), `0` otherwise. For `x = 1` this is the
analogue on `𝔤(F)` of `liftLie`, which lives on `𝔤⁰(F)`. -/
def descendLie (x : ↥d.G) (ω : Set d.ambient) (θ : ↥d.G → ℂ)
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

variable (d)

/-! ## 4. Descent of quasi-characters -/

/-- **Descent of quasi-characters to `𝔤_x(F)`** (Waldspurger 2010, §4.3, p. 1195: for a good
neighbourhood `ω` of `0` in `𝔤_x(F)`, "`θ_{x,ω}` est un quasi-caractère de `𝔤_x(F)`";
Beuzart-Plessis, Astérisque 418, Prop 4.1.1(iv) and (vi), p. 75; Thesis §4.1.1). For `x ∈ G(F)`
semisimple there is a neighbourhood `ω₀` of `0` such that, for every `ω ⊆ 𝔤_x(F)` open and closed in
`𝔤_x(F)`, invariant under `Z_G(x)(F)`, contained in `ω₀^{Z_G(x)(F)}` and with `e^ω ⊆ G(F)`, and
every quasi-character `θ` of `G(F)`, the function `θ_{x,ω}` (`descendLie`) is a quasi-character of
`𝔤_x(F)`. The hypotheses on `ω` are among the conclusions of `waldspurger_goodNbhd` for `ω₀`. -/
theorem exists_nhds_isLieQuasiCharacter_descendLie (x : ↥d.G)
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ ω : Set d.ambient,
      ω ⊆ lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient) →
      IsOpen (Subtype.val ⁻¹' ω : Set ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) →
      IsClosed (Subtype.val ⁻¹' ω : Set ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) →
      (∀ g : ↥d.G, g * x = x * g → ∀ X ∈ ω,
        ((g : d.ambientˣ) : d.ambient) * X * ((g⁻¹ : d.ambientˣ) : d.ambient) ∈ ω) →
      (∀ X ∈ ω, ∃ g : ↥d.G, ((g : d.ambientˣ) : d.ambient) = expA F X) →
      (∀ X ∈ ω, ∃ g : ↥d.G, g * x = x * g ∧ ∃ Y ∈ ω₀,
        X = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) →
      ∀ (ψ : NontrivialAddChar F) (θ : ↥d.G → ℂ), IsQuasiCharacter d.G d.lie d.bilin ψ θ →
        IsLieQuasiCharacter (grpCentralizer d.G (x : d.ambientˣ))
          (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) d.bilin ψ
          (d.descendLie x ω θ) := by
  let _ := isTopologicalRing_of_moduleTopology F d.ambient
  obtain ⟨U₁, hU₁, hcomm⟩ := exists_nhds_commute_mul_expA_conj_iff (F := F) hx
  obtain ⟨U₂, hU₂, hss⟩ := exists_nhds_isSS_mul_expA_conj (F := F) (A := d.ambient)
  obtain ⟨U₃, hU₃, hadd⟩ := exists_nhds_eventually_expA_conj_add (F := F) (A := d.ambient)
  refine ⟨U₁ ∩ U₂ ∩ U₃, inter_mem (inter_mem hU₁ hU₂) hU₃,
    fun ω hωsub hωo hωc hωinv hωexp hsmall ψ θ hθ => ?_⟩
  set xa : d.ambient := ((x : d.ambientˣ) : d.ambient) with hxa
  -- `x e^X ∈ G(F)` for `X ∈ ω`
  have hmem : ∀ X ∈ ω, ∃ g : ↥d.G, ((g : d.ambientˣ) : d.ambient) = xa * expA F X := fun X hX => by
    obtain ⟨g, hg⟩ := hωexp X hX
    exact ⟨x * g, by rw [Subgroup.coe_mul, Units.val_mul, hg]⟩
  -- the commutant of `x e^X`, semisimplicity of `x e^X` and `e^{X + Z} = e^X e^Z`, for `X ∈ ω`
  have hloc : ∀ X ∈ ω, (∀ W, Commute W (xa * expA F X) ↔ Commute W xa ∧ Commute W X) ∧
      (IsSS F X → IsSS F (xa * expA F X)) ∧
      ∀ᶠ Z in 𝓝 (0 : d.ambient), Commute X Z → expA F (X + Z) = expA F X * expA F Z := by
    intro X hX
    have hxX : Commute xa X := (mem_lieCentralizer.mp (hωsub hX)).2
    obtain ⟨g, hgx, Y, hY, rfl⟩ := hsmall X hX
    have hgx' : Commute ((g : d.ambientˣ) : d.ambient) xa :=
      congrArg (fun k : ↥d.G => ((k : d.ambientˣ) : d.ambient)) hgx
    have hxY : Commute xa Y := by
      have h := (commute_units_conj_iff (g : d.ambientˣ) xa Y).mp hxX
      rwa [mul_assoc, ← hgx'.eq, ← mul_assoc, Units.inv_mul, one_mul] at h
    exact ⟨hcomm g hgx' Y hY.1.1 hxY, hss xa hx g Y hY.1.2 hxX, hadd g Y hY.2⟩
  refine ⟨fun g hg Y Z hY hZ => ?_, fun X hXss => ?_⟩
  · -- invariance under `Z_G(x)(F)`
    obtain ⟨hgG, hgx⟩ := hg
    have hgx' : (⟨g, hgG⟩ : ↥d.G) * x = x * ⟨g, hgG⟩ :=
      Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp hgx)
    by_cases hYω : (Y : d.ambient) ∈ ω
    · have hZω : (Z : d.ambient) ∈ ω := by rw [hZ]; exact hωinv ⟨g, hgG⟩ hgx' _ hYω
      obtain ⟨y, hy⟩ := hmem _ hYω
      -- `x e^Y` is regular
      have hyr : y ∈ regularSet d.G d.lie := by
        obtain ⟨hc, hs, -⟩ := hloc _ hYω
        refine ⟨by rw [hy]; exact hs hY.2.1, ?_⟩
        rw [← lieCentralizer_lieCentralizer_eq (fun W => by rw [hy]; exact hc W)]
        exact hY.2.2
      -- `x e^{g Y g⁻¹} = g (x e^Y) g⁻¹`
      have hz : (((⟨g, hgG⟩ * y * (⟨g, hgG⟩ : ↥d.G)⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient) =
          xa * expA F (Z : d.ambient) := by
        have hgxa : (g : d.ambient) * xa = xa * g :=
          congrArg (fun k : ↥d.G => ((k : d.ambientˣ) : d.ambient)) hgx'
        rw [hZ, expA_units_conj]
        simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Units.val_mul, hy, ← mul_assoc, hgxa]
      rw [descendLie_eq θ hZω hz, descendLie_eq θ hYω hy]
      exact hθ.1 _ y hyr
    · have hZω : (Z : d.ambient) ∉ ω := fun h => hYω (by
        have hi : (⟨g, hgG⟩ : ↥d.G)⁻¹ * x = x * (⟨g, hgG⟩ : ↥d.G)⁻¹ :=
          (Commute.inv_left (show Commute (⟨g, hgG⟩ : ↥d.G) x from hgx')).eq
        have := hωinv _ hi _ h
        rw [hZ] at this
        simpa [mul_assoc] using this)
      rw [descendLie_of_notMem θ hZω, descendLie_of_notMem θ hYω]
  · by_cases hXω : (X : d.ambient) ∈ ω
    · -- the expansion of `θ` at `y = x e^X`, transported along `(𝔤_x)_X = 𝔤_y`
      obtain ⟨hc, hs, haddX⟩ := hloc _ hXω
      obtain ⟨y, hy⟩ := hmem _ hXω
      have hyc : ∀ W, Commute W ((y : d.ambientˣ) : d.ambient) ↔
          Commute W xa ∧ Commute W (X : d.ambient) := fun W => by rw [hy]; exact hc W
      have hG := lieGrpCentralizer_grpCentralizer_eq (G := d.G) hyc
      have h𝔤 := lieCentralizer_lieCentralizer_eq (𝔤 := d.lie) hyc
      obtain ⟨c, hcfin, ωy, hωy, hexp⟩ := hθ.2 y (by rw [hy]; exact hs hXss)
      obtain ⟨c', hfin', hsum, -⟩ := exists_coeff_transport ψ d.bilin _ _ _ _ hG h𝔤 c
      -- `X + Y ∈ ω` for `Y` near `0`
      obtain ⟨t, ht, htω⟩ := isOpen_induced_iff.mp hωo
      have hXt : (X : d.ambient) ∈ t := by
        have : X ∈ Subtype.val ⁻¹' t := by rw [htω]; exact hXω
        exact this
      have hN : ∀ᶠ Y in 𝓝 (0 : d.ambient), (X : d.ambient) + Y ∈ t :=
        (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
          (by simpa using ht.mem_nhds hXt)
      refine ⟨c', hfin'.mpr hcfin, _, inter_mem (inter_mem hN haddX) hωy,
        fun Y ⟨⟨hYt, hYadd⟩, hYy⟩ hY hYr Z hZ => ?_⟩
      have hZω : (Z : d.ambient) ∈ ω := by
        have : Z ∈ Subtype.val ⁻¹' t := by
          change (Z : d.ambient) ∈ t
          rw [hZ]; exact hYt
        rwa [htω] at this
      obtain ⟨z, hz⟩ := hmem _ hZω
      have hzy : ((z : d.ambientˣ) : d.ambient) = ((y : d.ambientˣ) : d.ambient) * expA F Y := by
        rw [hz, hZ, hYadd (mem_lieCentralizer.mp hY).2, hy, mul_assoc]
      rw [descendLie_eq θ hZω hz, hsum Y]
      exact hexp Y hYy (h𝔤 ▸ hY) (h𝔤 ▸ hYr) z hzy
    · -- off the closed set `ω` the zero expansion works
      obtain ⟨t, ht, htω⟩ := isOpen_induced_iff.mp hωc.isOpen_compl
      have hXt : (X : d.ambient) ∈ t := by
        have : X ∈ Subtype.val ⁻¹' t := by rw [htω]; exact hXω
        exact this
      have hN : ∀ᶠ Y in 𝓝 (0 : d.ambient), (X : d.ambient) + Y ∈ t :=
        (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
          (by simpa using ht.mem_nhds hXt)
      refine ⟨0, by simp, _, hN, fun Y hYt _ _ Z hZ => ?_⟩
      have hZω : (Z : d.ambient) ∉ ω := by
        have : Z ∈ Subtype.val ⁻¹' t := by
          change (Z : d.ambient) ∈ t
          rw [hZ]; exact hYt
        rw [htω] at this
        exact this
      rw [descendLie_of_notMem θ hZω]
      simp

end GGPData

end GSpinGGP
