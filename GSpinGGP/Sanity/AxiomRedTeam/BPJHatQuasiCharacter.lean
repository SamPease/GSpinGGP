/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.BPQuasiCharacterDecomp
import GSpinGGP.Sanity.NilpotentOrbit
import GSpinGGP.TraceFormula.LieJHatQC

/-!
# Red-team checks of `bp_prop_4_1_1_i_jHat` (BP Astérisque 418, Prop 4.1.1(i))

* **V for `zeroOrbit` on every datum** (`isLieQuasiCharacter_jHat_zeroOrbit_check`): on any
  `d : GGPData F` (abelian or not), `ĵ(0, ·) = 1` on `regularSetLie d.lie` (and on every
  `lieCentralizer d.lie X` for semisimple `X`), so `IsLieQuasiCharacter d.G d.lie d.bilin ψ
  (jHat ... (zeroOrbit ...))` holds without `bp_prop_4_1_1_i_jHat` or
  `hc_exists_isOrbitMeasure_isJHat` (using only `exists_isSelfDual`).
* **V at `toyD`, every orbit** (`toyD_bp_prop_4_1_1_i_jHat_check`, `toyD_jHatQC_check`): on the
  split torus `toyD` (`W = 0`, `V` a line), every nilpotent orbit is `zeroOrbit`, so both the
  axiom's conclusion on `d.lie` and `d.JHatQC ψ` on `d.lieZero` hold without
  `bp_prop_4_1_1_i_jHat`.
* **Junk values** (`isLieQuasiCharacter_jHat_of_not_exists`, `congr_regularSet_check`): when no
  `IsJHat` representative exists, Lean's `jHat` defaults to `0`, which trivially satisfies
  `IsLieQuasiCharacter`; modifying a function off `regularSetLie` preserves `IsLieQuasiCharacter`.
* **V on the nonabelian `𝔰𝔩₂` model, nonzero regular nilpotent orbit `regOrbit`**
  (`Sanity/NilpotentOrbit.lean`): proved without `bp_prop_4_1_1_i_jHat` or
  `hc_exists_isOrbitMeasure_isJHat`:
  - `jHat_conj_eq_of_isOrbitMeasure`: general conjugation invariance of `jHat` on `𝔤_reg` when `b`
    is `G`-invariant and an orbit measure exists;
  - `sl2_jHat_regOrbit_locallyConstant`: `ĵ(O_reg, ·)` is locally constant on all of `𝔰𝔩₂_reg(F)`
    (from `jHat_regOrbit_split`, `jHat_regOrbit_elliptic`, `isOpen_isSquare_ne_zero`,
    `isOpen_not_isSquare_ne_zero`, and `eventually_absF_eq`);
  - `sl2_isLieQuasiCharacter_jHat_regOrbit`: `IsLieQuasiCharacter (GL2 F) sl2 trForm ψ
    (fun Y => jHat (GL2 F) sl2 trForm ψ regOrbit Y)` holds in full (both at `X = 0` and at every
    regular semisimple `X ∈ 𝔰𝔩₂(F)`).
* **Compatibility**: `GGPData.end_step_of_jHat` consumes `fun d _ _ => d.jHatQC ψ` with no wrapper,
  and `jHatQC` composes cleanly with `bp_sqrt_weylDiscLie_mul_locallyBounded`.

Not covered on a `GGPData`: nonzero non-regular nilpotent orbits on a nonabelian `GGPData` (no
nonabelian `GGPData` witness with computed `ĵ` is built in `Sanity/`).
-/

open MeasureTheory Topology Filter GSpinGGP GSpinGGP.Sanity GSpinGGP.Sanity.NilpotentOrbit

noncomputable section

namespace GSpinGGP.AxiomRedTeam

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

local notation "𝕋" => (toyD (F := F))

/-! ## 1. `zeroOrbit` on every datum `d` (V, without `bp_prop_4_1_1_i_jHat`) -/

/-- On any `(G, 𝔤, b, ψ)` with `b|_𝔤` nondegenerate and `𝔤_reg` open, `ĵ(0, X) = 1` for every
regular semisimple `X ∈ 𝔤`. Proved without `bp_prop_4_1_1_i_jHat` or
`hc_exists_isOrbitMeasure_isJHat`. -/
theorem jHat_zeroOrbit_eq_one_of_isRegularSS {A : Type*} [Ring A] [Algebra F A]
    [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]
    (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A) (b : LinearMap.BilinForm F A)
    (ψ : NontrivialAddChar F) (hnd : (restrictForm 𝔤 b).Nondegenerate)
    (hopen : IsOpen {Y : ↥𝔤 | IsRegularSS 𝔤 (Y : A)})
    {X : A} (hX : X ∈ 𝔤) (hXr : IsRegularSS 𝔤 X) :
    jHat G 𝔤 b ψ (zeroOrbit G 𝔤) X = 1 := by
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔤
  haveI := isModuleTopology_lieSubalgebra 𝔤
  haveI := t2Space_of_moduleTopology F A
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔤
  have hsd := isSelfDual_selfDualHaar_of_nondegenerate 𝔤 hnd ψ
  haveI := hsd.1
  have hj1 : IsJHat G 𝔤 b ψ (zeroOrbit G 𝔤) (fun _ => 1) := isJHat_zeroOrbit_one G 𝔤 b ψ
  have hex : ∃ j, IsJHat G 𝔤 b ψ (zeroOrbit G 𝔤) j := ⟨_, hj1⟩
  unfold jHat
  rw [dite_eq_left hex, dite_eq_left hX]
  exact eqOn_of_isJHat hsd hex.choose_spec hj1 hopen le_rfl
    (show (⟨X, hX⟩ : ↥𝔤) ∈ {Y : ↥𝔤 | IsRegularSS 𝔤 (Y : A)} from hXr)

/-- **(V) The conclusion of `bp_prop_4_1_1_i_jHat` for `zeroOrbit` on every datum `d`**, proved
without `bp_prop_4_1_1_i_jHat` or `hc_exists_isOrbitMeasure_isJHat` (uses only `exists_isSelfDual`
via `isSelfDual_selfDualHaar_of_nondegenerate`). -/
theorem isLieQuasiCharacter_jHat_zeroOrbit_check (d : GGPData F) (ψ : NontrivialAddChar F) :
    IsLieQuasiCharacter d.G d.lie d.bilin ψ
      (fun Y => jHat d.G d.lie d.bilin ψ (zeroOrbit d.G d.lie) (Y : d.ambient)) := by
  have hss1 : IsSS F (((1 : ↥d.G) : d.ambientˣ) : d.ambient) := by
    unfold IsSS
    simp only [OneMemClass.coe_one, Units.val_one, LinearMap.mulLeft_one]
    exact Module.End.isSemisimple_id
  have h𝔤1 : lieCentralizer d.lie (((1 : ↥d.G) : d.ambientˣ) : d.ambient) = d.lie := by
    refine LieSubalgebra.ext _ _ fun Y => ?_
    simp [mem_lieCentralizer]
  have hnd : (restrictForm d.lie d.bilin).Nondegenerate := by
    have h := restrictForm_lieCentralizer_nondegenerate d 1 hss1
    rwa [h𝔤1] at h
  have hopen : IsOpen {Y : ↥d.lie | IsRegularSS d.lie (Y : d.ambient)} := by
    have h := isOpen_setOf_isRegularSS_lieCentralizer d 1 hss1
    rwa [h𝔤1] at h
  have h1 : IsLieQuasiCharacter d.G d.lie d.bilin ψ (fun _ : ↥d.lie => (1 : ℂ)) := by
    refine ⟨fun _ _ _ _ _ _ => rfl, fun X hXss => ?_⟩
    obtain ⟨g, hgss, hcomm⟩ := d.exists_commute_iff X.property hXss
    have h𝔤 : lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient) =
        lieCentralizer d.lie (X : d.ambient) :=
      lieCentralizer_eq_of_commute_iff hcomm
    have hndX : (restrictForm (lieCentralizer d.lie (X : d.ambient)) d.bilin).Nondegenerate := by
      rw [← h𝔤]; exact restrictForm_lieCentralizer_nondegenerate d g hgss
    have hopenX : IsOpen {Y : ↥(lieCentralizer d.lie (X : d.ambient)) |
        IsRegularSS (lieCentralizer d.lie (X : d.ambient)) (Y : d.ambient)} := by
      rw [← h𝔤]; exact isOpen_setOf_isRegularSS_lieCentralizer d g hgss
    classical
    refine ⟨fun O' => if O' = zeroOrbit _ _ then 1 else 0,
      (Set.finite_singleton
          (zeroOrbit (lieGrpCentralizer d.G (X : d.ambient))
            (lieCentralizer d.lie (X : d.ambient)))).subset
        (fun O' hO' => by
          by_contra hne; exact hO' (by simp [show O' ≠ zeroOrbit _ _ from hne])),
      Set.univ, Filter.univ_mem, fun Y _ hYc hYr Z _ => ?_⟩
    rw [finsum_eq_single _ (zeroOrbit _ _) (fun O' hO' => by simp [hO'])]
    simp only [↓reduceIte, one_mul]
    exact (jHat_zeroOrbit_eq_one_of_isRegularSS _ _ _ ψ hndX hopenX hYc hYr).symm
  refine h1.congr_regularSet d.conj_mem_lie_of_mem fun Y hYr => ?_
  exact (jHat_zeroOrbit_eq_one_of_isRegularSS d.G d.lie d.bilin ψ hnd hopen Y.property hYr).symm

/-! ## 2. The split torus `toyD` (V for every orbit, without `bp_prop_4_1_1_i_jHat`) -/

/-- **(V) Full conclusion of `bp_prop_4_1_1_i_jHat` at `toyD`, for every nilpotent orbit**,
proved without `bp_prop_4_1_1_i_jHat`. -/
theorem toyD_bp_prop_4_1_1_i_jHat_check (ψ : NontrivialAddChar F)
    (O : NilOrbit (𝕋).G (𝕋).lie) :
    IsLieQuasiCharacter (𝕋).G (𝕋).lie (𝕋).bilin ψ
      (fun Y => jHat (𝕋).G (𝕋).lie (𝕋).bilin ψ O (Y : (𝕋).ambient)) := by
  rw [toyD_nilOrbit_eq_zero _ _ le_rfl O]
  exact isLieQuasiCharacter_jHat_zeroOrbit_check (𝕋) ψ

/-- **(V) Full `JHatQC` conclusion at `toyD`**, proved without `bp_prop_4_1_1_i_jHat`. -/
theorem toyD_jHatQC_check (ψ : NontrivialAddChar F) : (𝕋).JHatQC ψ := by
  intro O _ ψ'
  have hL : lieCentralizer (𝕋).lieZero 0 ≤ (𝕋).lie := fun Y hY => (𝕋).lieZero_le_lie hY.1
  rw [toyD_nilOrbit_eq_zero _ _ hL O]
  have hsd : ∃ μ, IsSelfDual μ (restrictForm (lieCentralizer (𝕋).lieZero 0) (𝕋).bilin) ψ := by
    refine ⟨Measure.dirac 0, isSelfDual_dirac_zero _ ψ⟩
  have hfun : (fun Y : ↥(𝕋).lieZero =>
      jHat (lieGrpCentralizer (𝕋).G 0) (lieCentralizer (𝕋).lieZero 0) (𝕋).bilin ψ
        (zeroOrbit _ _) (Y : (𝕋).ambient)) = fun _ => 1 := by
    funext Y
    have hY0 : (Y : (𝕋).ambient) ∈ lieCentralizer (𝕋).lieZero 0 := by
      rw [lieCentralizer_zero]; exact Y.property
    exact jHat_zeroOrbit_eq_one _ _ _ ψ hsd (toyD_isRegularSS _ hL) hY0
  rw [hfun]
  exact toyD_isLieQuasiCharacter_one ψ'

/-! ## 3. Junk values of `jHat` cannot break `bp_prop_4_1_1_i_jHat` -/

/-- When `¬ ∃ j, IsJHat G 𝔤 b ψ O j`, Lean's `jHat` defaults to `0`, which trivially satisfies
`IsLieQuasiCharacter`. Thus `bp_prop_4_1_1_i_jHat` encodes no hidden existence on its LHS. -/
theorem isLieQuasiCharacter_jHat_of_not_exists {A : Type*} [Ring A] [Algebra F A]
    [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]
    (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A) (b : LinearMap.BilinForm F A)
    (ψ : NontrivialAddChar F) (O : NilOrbit G 𝔤)
    (hnot : ¬ ∃ j, IsJHat G 𝔤 b ψ O j) :
    IsLieQuasiCharacter G 𝔤 b ψ (fun Y => jHat G 𝔤 b ψ O (Y : A)) := by
  have h0 : (fun Y : ↥𝔤 => jHat G 𝔤 b ψ O (Y : A)) = 0 := by
    funext Y; simp [jHat, hnot]
  rw [h0]
  exact ⟨fun _ _ _ _ _ _ => rfl, fun _ _ => ⟨0, by simp, Set.univ, Filter.univ_mem,
    fun _ _ _ _ _ _ => by simp⟩⟩

/-! ## 4. Nonabelian `𝔰𝔩₂` model, regular nilpotent orbit `regOrbit` (V) -/

/-- General conjugation invariance of `jHat` on `𝔤_reg` when `G` normalizes `𝔤`, preserves `b`,
`b|_𝔤` is nondegenerate, `𝔤_reg` is open, and `O` carries an orbit measure. -/
theorem jHat_conj_eq_of_isOrbitMeasure {A : Type*} [Ring A] [Algebra F A]
    [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]
    {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A} {b : LinearMap.BilinForm F A}
    (ψ : NontrivialAddChar F)
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤)
    (hb : ∀ g ∈ G, ∀ X Y : A, b ((g : A) * X * (↑g⁻¹ : A)) ((g : A) * Y * (↑g⁻¹ : A)) = b X Y)
    (hnd : (restrictForm 𝔤 b).Nondegenerate)
    (hopen : IsOpen {Y : ↥𝔤 | IsRegularSS 𝔤 (Y : A)})
    {O : NilOrbit G 𝔤} (hμ : ∃ μ, IsOrbitMeasure G 𝔤 b ψ O μ)
    {g : Aˣ} (hg : g ∈ G) {X : A} (hX : X ∈ 𝔤) (hXr : IsRegularSS 𝔤 X) :
    jHat G 𝔤 b ψ O ((g : A) * X * (↑g⁻¹ : A)) = jHat G 𝔤 b ψ O X := by
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔤
  haveI := isModuleTopology_lieSubalgebra 𝔤
  haveI := t2Space_of_moduleTopology F A
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔤
  have hsd := isSelfDual_selfDualHaar_of_nondegenerate 𝔤 hnd ψ
  haveI := hsd.1
  by_cases hj : ∃ j, IsJHat G 𝔤 b ψ O j
  · have hgi : g⁻¹ ∈ G := G.inv_mem hg
    -- Conjugation by `g` as a linear equivalence of `↥𝔤`
    let φ : ↥𝔤 ≃ₗ[F] ↥𝔤 :=
      { toFun := fun Y => ⟨(g : A) * Y * (↑g⁻¹ : A), hG g hg Y.val Y.property⟩
        invFun := fun Y => ⟨(↑g⁻¹ : A) * Y * (g : A), by
          simpa using hG g⁻¹ hgi Y.val Y.property⟩
        map_add' := fun X₁ X₂ => Subtype.ext (by simp [mul_add, add_mul])
        map_smul' := fun c X₁ => Subtype.ext (by
          simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc])
        left_inv := fun Y => Subtype.ext (by simp [mul_assoc])
        right_inv := fun Y => Subtype.ext (by simp [mul_assoc]) }
    have hφc : Continuous φ := IsModuleTopology.continuous_of_linearMap φ.toLinearMap
    have hφc' : Continuous φ.symm := IsModuleTopology.continuous_of_linearMap φ.symm.toLinearMap
    let eφ : ↥𝔤 ≃ₜ ↥𝔤 := ⟨φ.toEquiv, hφc, hφc'⟩
    have hφb : ∀ U V : ↥𝔤, restrictForm 𝔤 b (φ U) (φ V) = restrictForm 𝔤 b U V :=
      fun U V => hb g hg U.val V.val
    have hφinvb : ∀ U V : ↥𝔤, restrictForm 𝔤 b (φ.symm U) (φ.symm V) = restrictForm 𝔤 b U V := by
      intro U V
      change b ((↑g⁻¹ : A) * U.val * (g : A)) ((↑g⁻¹ : A) * V.val * (g : A)) = b U.val V.val
      simpa using hb g⁻¹ hgi U.val V.val
    have hsd_map : (selfDualHaar 𝔤 b ψ).map φ = selfDualHaar 𝔤 b ψ :=
      isSelfDual_unique (hsd.map φ hφc hφc' hφb) hsd
    have hsd_symm : (selfDualHaar 𝔤 b ψ).map φ.symm = selfDualHaar 𝔤 b ψ :=
      isSelfDual_unique (hsd.map φ.symm hφc' hφc hφinvb) hsd
    have hμspec : IsOrbitMeasure G 𝔤 b ψ O (orbitMeasure G 𝔤 b ψ O) := by
      unfold orbitMeasure; rw [dite_eq_left hμ]; exact hμ.choose_spec
    have hμ_map : (orbitMeasure G 𝔤 b ψ O).map φ = orbitMeasure G 𝔤 b ψ O := by
      ext S hS
      rw [Measure.map_apply hφc.measurable hS]
      have hpre : φ ⁻¹' S = Subtype.val ⁻¹' (conjAd F g ⁻¹' (Subtype.val '' S)) := by
        ext Y
        simp only [Set.mem_preimage, Set.mem_image, Subtype.exists]
        constructor
        · intro hYS
          exact ⟨(φ Y).val, (φ Y).property, hYS, rfl⟩
        · rintro ⟨Z, hZ, hZS, hZY⟩
          have : φ Y = ⟨Z, hZ⟩ := Subtype.ext hZY.symm
          rwa [this]
      rw [hpre]
      exact hμspec.2.1 g hg S hS
    have hφreg : Set.MapsTo φ {Y : ↥𝔤 | IsRegularSS 𝔤 (Y : A)}
        {Y : ↥𝔤 | IsRegularSS 𝔤 (Y : A)} := fun Y hY =>
      isRegularSS_conj_of_ad G 𝔤 (fun u X' hX' => hG u.val u.property X' hX') ⟨g, hg⟩ hY
    -- `j ∘ φ` also satisfies `IsJHat`
    set j := hj.choose
    have hj_spec : IsJHat G 𝔤 b ψ O j := hj.choose_spec
    have hj_comp : IsJHat G 𝔤 b ψ O (j ∘ φ) := by
      refine ⟨hj_spec.1.comp hφc.continuousOn hφreg, ?_, fun f hf => ?_⟩
      · have := hj_spec.2.1
        rw [← hsd_map] at this
        exact (locallyIntegrable_map_homeomorph eφ).mp this
      · have hf' : IsTestFn (f ∘ φ.symm) :=
          ⟨hf.1.comp_continuous hφc', hf.2.comp_homeomorph eφ.symm⟩
        have hfour : ∀ Y : ↥𝔤,
            fourierLie 𝔤 b ψ (f ∘ φ.symm) (φ Y) = fourierLie 𝔤 b ψ f Y := by
          intro Y
          unfold fourierLie fourierWRT
          conv_lhs => rw [← hsd_map]
          change ∫ Z, (f ∘ φ.symm) Z * ψ (restrictForm 𝔤 b Z (φ Y))
              ∂(Measure.map eφ.toMeasurableEquiv (selfDualHaar 𝔤 b ψ)) = _
          rw [integral_map_equiv eφ.toMeasurableEquiv]
          refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
          change f (φ.symm (φ Z)) * ψ (restrictForm 𝔤 b (φ Z) (φ Y)) =
            f Z * ψ (restrictForm 𝔤 b Z Y)
          rw [φ.symm_apply_apply, hφb]
        have hL : ∫ Y, fourierLie 𝔤 b ψ f Y ∂(orbitMeasure G 𝔤 b ψ O) =
            ∫ Y, fourierLie 𝔤 b ψ (f ∘ φ.symm) Y ∂(orbitMeasure G 𝔤 b ψ O) := by
          conv_rhs => rw [← hμ_map]
          change _ = ∫ Y, fourierLie 𝔤 b ψ (f ∘ φ.symm) Y
              ∂(Measure.map eφ.toMeasurableEquiv (orbitMeasure G 𝔤 b ψ O))
          rw [integral_map_equiv eφ.toMeasurableEquiv]
          exact integral_congr_ae (Eventually.of_forall fun Y => (hfour Y).symm)
        have hR : ∫ Y, f Y * j (φ Y) ∂(selfDualHaar 𝔤 b ψ) =
            ∫ Y, (f ∘ φ.symm) Y * j Y ∂(selfDualHaar 𝔤 b ψ) := by
          conv_rhs => rw [← hsd_map]
          change _ = ∫ Y, (f ∘ φ.symm) Y * j Y
              ∂(Measure.map eφ.toMeasurableEquiv (selfDualHaar 𝔤 b ψ))
          rw [integral_map_equiv eφ.toMeasurableEquiv]
          refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
          change f Y * j (φ Y) = f (φ.symm (φ Y)) * j (φ Y)
          rw [φ.symm_apply_apply]
        simp only [Function.comp_apply]
        rw [hL, hR]
        exact hj_spec.2.2 (f ∘ φ.symm) hf'
    have hX' : (g : A) * X * (↑g⁻¹ : A) ∈ 𝔤 := hG g hg X hX
    simp only [jHat, hj, hX', hX, ↓reduceDIte]
    exact eqOn_of_isJHat hsd hj_comp hj_spec hopen le_rfl
      (show (⟨X, hX⟩ : ↥𝔤) ∈ {Y : ↥𝔤 | IsRegularSS 𝔤 (Y : A)} from hXr)
  · simp [jHat, hj]

/-- On `𝔰𝔩₂`, every `X ∈ sl2` satisfies `X² = (-det X) • 1`. -/
theorem sl2_mul_self (X : ↥(sl2 : LieSubalgebra F (M2 F))) :
    (X : M2 F) * (X : M2 F) = (-(X : M2 F).det) • (1 : M2 F) := by
  have htr : (X : M2 F) 0 0 + (X : M2 F) 1 1 = 0 := by
    have := X.property; rwa [mem_sl2, Matrix.trace_fin_two] at this
  have h11 : (X : M2 F) 1 1 = -(X : M2 F) 0 0 := eq_neg_of_add_eq_zero_right htr
  ext i j
  match i, j with
  | 0, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, h11]; ring
  | 0, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two, h11]; ring
  | 1, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two, h11]; ring
  | 1, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, h11]; ring

/-- In `𝔰𝔩₂(F)`, every `Y ∈ sl2` commuting with `X` (`det X ≠ 0`) is a scalar multiple of `X`. -/
theorem sl2_mem_lieCentralizer_exists_smul (X : ↥(sl2 : LieSubalgebra F (M2 F)))
    (hdet : (X : M2 F).det ≠ 0) {Y : M2 F}
    (hY : Y ∈ lieCentralizer (sl2 : LieSubalgebra F (M2 F)) (X : M2 F)) :
    ∃ c : F, Y = c • (X : M2 F) := by
  obtain ⟨hYsl, hYX⟩ := mem_lieCentralizer.mp hY
  have htrX : (X : M2 F) 1 1 = -(X : M2 F) 0 0 := by
    have := X.property; rw [mem_sl2, Matrix.trace_fin_two] at this; linear_combination this
  have htrY : Y 1 1 = -Y 0 0 := by
    rw [mem_sl2, Matrix.trace_fin_two] at hYsl; linear_combination hYsl
  have h00 := congrFun (congrFun hYX 0) 0
  have h01 := congrFun (congrFun hYX 0) 1
  have h10 := congrFun (congrFun hYX 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, htrX, htrY] at h00 h01 h10
  have e1 : (X : M2 F) 0 1 * Y 1 0 = Y 0 1 * (X : M2 F) 1 0 := by linear_combination h00
  have e2 : (X : M2 F) 0 0 * Y 0 1 = Y 0 0 * (X : M2 F) 0 1 := by
    have : 2 * ((X : M2 F) 0 0 * Y 0 1 - Y 0 0 * (X : M2 F) 0 1) = 0 := by
      linear_combination h01
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left two_ne_zero)
  have e3 : (X : M2 F) 1 0 * Y 0 0 = Y 1 0 * (X : M2 F) 0 0 := by
    have : 2 * ((X : M2 F) 1 0 * Y 0 0 - Y 1 0 * (X : M2 F) 0 0) = 0 := by
      linear_combination h10
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left two_ne_zero)
  by_cases ha : (X : M2 F) 0 0 ≠ 0
  · refine ⟨Y 0 0 / (X : M2 F) 0 0, ?_⟩
    ext i j; match i, j with
    | 0, 0 => simp [div_mul_cancel₀ _ ha]
    | 0, 1 =>
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, ← e2, mul_div_cancel_left₀ _ ha]
    | 1, 0 =>
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, mul_comm (Y 0 0), e3, mul_div_cancel_right₀ _ ha]
    | 1, 1 => simp [htrX, htrY, div_mul_cancel₀ _ ha]
  · push Not at ha
    by_cases hb : (X : M2 F) 0 1 ≠ 0
    · refine ⟨Y 0 1 / (X : M2 F) 0 1, ?_⟩
      have hY00 : Y 0 0 = 0 := by
        rw [ha, zero_mul] at e2; exact (mul_eq_zero.mp e2.symm).resolve_right hb
      ext i j; match i, j with
      | 0, 0 => simp [ha, hY00]
      | 0, 1 => simp [div_mul_cancel₀ _ hb]
      | 1, 0 =>
        simp only [Matrix.smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, ← e1, mul_div_cancel_left₀ _ hb]
      | 1, 1 => simp [htrX, htrY, ha, hY00]
    · push Not at hb
      exfalso; apply hdet
      rw [Matrix.det_fin_two, ha, hb]; ring

/-- In `𝔰𝔩₂(F)`, `IsRegularSS sl2 X ↔ det X ≠ 0` (public helper for the `𝔰𝔩₂` red-team checks). -/
theorem sl2_isRegularSS_iff_det_ne_zero (X : ↥(sl2 : LieSubalgebra F (M2 F))) :
    IsRegularSS sl2 (X : M2 F) ↔ (X : M2 F).det ≠ 0 := by
  have hsq := sl2_mul_self X
  constructor
  · rintro ⟨hss, hab⟩ hdet
    rw [hdet, neg_zero, zero_smul] at hsq
    have hX0 : (X : M2 F) = 0 := by
      have hnil : IsNilpotent (LinearMap.mulLeft F (X : M2 F)) :=
        ⟨2, by ext M; simp [sq, ← mul_assoc, hsq]⟩
      have h0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hnil hss
      simpa using LinearMap.congr_fun h0 (1 : M2 F)
    have hE : (E : M2 F) ∈ lieCentralizer sl2 (X : M2 F) :=
      mem_lieCentralizer.mpr ⟨E_mem, by rw [hX0, zero_mul, mul_zero]⟩
    have hF : (Fm : M2 F) ∈ lieCentralizer sl2 (X : M2 F) :=
      mem_lieCentralizer.mpr ⟨Fm_mem, by rw [hX0, zero_mul, mul_zero]⟩
    have hc := congrArg Subtype.val (hab.trivial ⟨E, hE⟩ ⟨Fm, hF⟩)
    simp only [LieSubalgebra.coe_bracket, Ring.lie_def, ZeroMemClass.coe_zero] at hc
    have h00 := congrFun (congrFun hc 0) 0
    simp [E, Fm] at h00
  · intro hdet
    have hss : IsSS F (X : M2 F) := by
      rw [isSS_iff_squarefree_minpoly]
      set d : F := -(X : M2 F).det
      have hd0 : d ≠ 0 := neg_ne_zero.mpr hdet
      set p : Polynomial F := Polynomial.X ^ 2 - Polynomial.C d
      have hp_eval : Polynomial.aeval (X : M2 F) p = 0 := by
        simp [p, sq, hsq, Algebra.algebraMap_eq_smul_one]
      have hp_sqf : Squarefree p := by
        refine Polynomial.Separable.squarefree ?_
        have hderiv : Polynomial.derivative p = Polynomial.C (2 : F) * Polynomial.X := by
          simp [p, Polynomial.derivative_pow, map_ofNat]
        change IsCoprime p (Polynomial.derivative p)
        rw [hderiv]
        refine ⟨Polynomial.C (-d⁻¹), Polynomial.C ((2 * d)⁻¹) * Polynomial.X, ?_⟩
        have h2 : (2 : F) ≠ 0 := two_ne_zero
        calc Polynomial.C (-d⁻¹) * (Polynomial.X ^ 2 - Polynomial.C d) +
              Polynomial.C ((2 * d)⁻¹) * Polynomial.X * (Polynomial.C (2 : F) * Polynomial.X)
            = (Polynomial.C (-d⁻¹) + Polynomial.C ((2 * d)⁻¹) * Polynomial.C (2 : F)) *
                Polynomial.X ^ 2 - Polynomial.C (-d⁻¹) * Polynomial.C d := by ring
          _ = Polynomial.C (-d⁻¹ + (2 * d)⁻¹ * 2) * Polynomial.X ^ 2 -
                Polynomial.C (-d⁻¹ * d) := by simp only [← map_mul, ← map_add]
          _ = 1 := by
              have ha : -d⁻¹ + (2 * d)⁻¹ * 2 = 0 := by field_simp; ring
              have hb : -d⁻¹ * d = -1 := by field_simp
              rw [ha, hb, map_zero, zero_mul, zero_sub, map_neg, map_one, neg_neg]
      exact hp_sqf.squarefree_of_dvd (minpoly.dvd F (X : M2 F) hp_eval)
    refine ⟨hss, isLieAbelian_iff_forall_commute.mpr fun Y₁ hY₁ Y₂ hY₂ => ?_⟩
    obtain ⟨c₁, rfl⟩ := sl2_mem_lieCentralizer_exists_smul X hdet hY₁
    obtain ⟨c₂, rfl⟩ := sl2_mem_lieCentralizer_exists_smul X hdet hY₂
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_comm]

/-- Every regular semisimple `X ∈ 𝔰𝔩₂(F)` is `GL₂(F)`-conjugate to `x • H` if `-det X = x²`, or to
`!![0, 1; -det X, 0]` if `-det X` is not a square. -/
theorem sl2_exists_conj_split_or_elliptic (X : ↥(sl2 : LieSubalgebra F (M2 F)))
    (hdet : (X : M2 F).det ≠ 0) :
    (∀ x : F, -(X : M2 F).det = x ^ 2 → ∃ g : (M2 F)ˣ,
      (g : M2 F) * (X : M2 F) * ((g⁻¹ : (M2 F)ˣ) : M2 F) = x • H) ∧
    (¬ IsSquare (-(X : M2 F).det) → ∃ g : (M2 F)ˣ,
      (g : M2 F) * (X : M2 F) * ((g⁻¹ : (M2 F)ˣ) : M2 F) =
        (1 : F) • !![0, 1; -(X : M2 F).det, 0]) := by
  have htr : (X : M2 F) 1 1 = -(X : M2 F) 0 0 := by
    have := X.property; rw [mem_sl2, Matrix.trace_fin_two] at this; linear_combination this
  set a := (X : M2 F) 0 0
  set b := (X : M2 F) 0 1
  set c := (X : M2 F) 1 0
  have hdet_eq : -(X : M2 F).det = a ^ 2 + b * c := by
    rw [Matrix.det_fin_two, htr]; ring
  have mkUnit : ∀ P : M2 F, P.det ≠ 0 → ∃ g : (M2 F)ˣ, (g : M2 F) = P := fun P hP =>
    ⟨Matrix.nonsingInvUnit P (isUnit_iff_ne_zero.mpr hP), rfl⟩
  have conj_of_mul : ∀ (P Y : M2 F), P.det ≠ 0 → (X : M2 F) * P = P * Y →
      ∃ g : (M2 F)ˣ, (g : M2 F) * (X : M2 F) * ((g⁻¹ : (M2 F)ˣ) : M2 F) = Y := by
    intro P Y hP hXP
    obtain ⟨p, hp⟩ := mkUnit P hP
    refine ⟨p⁻¹, ?_⟩
    have hp1 : ((p⁻¹ : (M2 F)ˣ) : M2 F) * ((p : (M2 F)ˣ) : M2 F) = 1 := Units.inv_mul p
    calc ((p⁻¹ : (M2 F)ˣ) : M2 F) * (X : M2 F) * (((p⁻¹)⁻¹ : (M2 F)ˣ) : M2 F)
        = ((p⁻¹ : (M2 F)ˣ) : M2 F) * ((X : M2 F) * (p : (M2 F)ˣ)) := by rw [inv_inv, mul_assoc]
      _ = ((p⁻¹ : (M2 F)ˣ) : M2 F) * ((p : (M2 F)ˣ) * Y) := by rw [hp, hXP]
      _ = Y := by rw [← mul_assoc, hp1, one_mul]
  constructor
  · intro x hx
    have hx0 : x ≠ 0 := fun h =>
      hdet (by rw [h, zero_pow two_ne_zero] at hx; exact neg_eq_zero.mp hx)
    have hbc : b * c = x ^ 2 - a ^ 2 := by linear_combination hx - hdet_eq
    by_cases hb : b ≠ 0
    · refine conj_of_mul !![b, b; x - a, -x - a] (x • H) ?_ ?_
      · simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one]
        have : b * (-x - a) - b * (x - a) = -(2 * b * x) := by ring
        rw [this]
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hb) hx0)
      · ext i j; match i, j with
        | 0, 0 => simp [H, Matrix.mul_apply, Fin.sum_univ_two, a, b]; ring
        | 0, 1 => simp [H, Matrix.mul_apply, Fin.sum_univ_two, a, b]; ring
        | 1, 0 =>
          simp [H, Matrix.mul_apply, Fin.sum_univ_two, a, b, htr]
          linear_combination hbc
        | 1, 1 =>
          simp [H, Matrix.mul_apply, Fin.sum_univ_two, a, b, htr]
          linear_combination hbc
    · push Not at hb
      have hax : a ^ 2 = x ^ 2 := by rw [hb, zero_mul] at hbc; linear_combination hbc
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hax with rfl | hneg
      · refine conj_of_mul !![2 * a, 0; c, 1] (a • H) ?_ ?_
        · simp [Matrix.det_fin_two, mul_ne_zero two_ne_zero hx0]
        · ext i j; match i, j with
          | 0, 0 => simp [H, Matrix.mul_apply, Fin.sum_univ_two, a, b, hb]; ring
          | 0, 1 => simp [H, Matrix.mul_apply, Fin.sum_univ_two, b, hb]
          | 1, 0 => simp [H, Matrix.mul_apply, Fin.sum_univ_two, a, c, htr]; ring
          | 1, 1 => simp [H, Matrix.mul_apply, Fin.sum_univ_two, a, htr]
      · refine conj_of_mul !![0, -2 * x; 1, c] (x • H) ?_ ?_
        · simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one]
          have : 0 * c - -2 * x * 1 = 2 * x := by ring
          rw [this]; exact mul_ne_zero two_ne_zero hx0
        · ext i j; match i, j with
          | 0, 0 => simp [H, Matrix.mul_apply, Fin.sum_univ_two, b, hb]
          | 0, 1 => simp [H, Matrix.mul_apply, Fin.sum_univ_two, a, b, hb, hneg]; ring
          | 1, 0 => simp [H, Matrix.mul_apply, Fin.sum_univ_two, a, htr, hneg]
          | 1, 1 => simp [H, Matrix.mul_apply, Fin.sum_univ_two, a, c, htr, hneg]; ring
  · intro hnsq
    have hb : b ≠ 0 := by
      intro hb0
      apply hnsq
      refine ⟨a, ?_⟩
      rw [hdet_eq, hb0, zero_mul, add_zero, sq]
    refine conj_of_mul !![b, 0; -a, 1] ((1 : F) • !![0, 1; -(X : M2 F).det, 0])
      (by rw [Matrix.det_fin_two]; simpa using hb) ?_
    ext i j; match i, j with
    | 0, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two, a, b]; ring
    | 0, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two, a, b]
    | 1, 0 =>
      simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, htr, hdet_eq]
      ring
    | 1, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two, a, htr]

/-- `trForm` is nondegenerate on `sl2`. -/
theorem sl2_restrictForm_nondegenerate :
    (restrictForm (sl2 : LieSubalgebra F (M2 F)) trForm).Nondegenerate := by
  have hL : ∀ X : ↥(sl2 : LieSubalgebra F (M2 F)),
      (∀ Y, restrictForm (sl2 : LieSubalgebra F (M2 F)) trForm X Y = 0) → X = 0 := by
    intro X hX
    have htr : (X : M2 F) 1 1 = -(X : M2 F) 0 0 := by
      have := X.property; rw [mem_sl2, Matrix.trace_fin_two] at this; linear_combination this
    have hH : (X : M2 F) 0 0 = 0 := by
      have h := hX sH
      change Matrix.trace ((X : M2 F) * H) = 0 at h
      simp only [H, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, htr,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h
      have : 2 * (X : M2 F) 0 0 = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have hF : (X : M2 F) 0 1 = 0 := by
      have h := hX sF
      change Matrix.trace ((X : M2 F) * Fm) = 0 at h
      simpa [Fm, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] using h
    have hE : (X : M2 F) 1 0 = 0 := by
      have h := hX sE
      change Matrix.trace ((X : M2 F) * E) = 0 at h
      simpa [E, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] using h
    refine Subtype.ext ?_
    ext i j; match i, j with
    | 0, 0 => simp [hH]
    | 0, 1 => simp [hF]
    | 1, 0 => simp [hE]
    | 1, 1 => simp [htr, hH]
  refine ⟨hL, fun Y hY => hL Y fun X => ?_⟩
  have := hY X
  change Matrix.trace ((X : M2 F) * (Y : M2 F)) = 0 at this
  change Matrix.trace ((Y : M2 F) * (X : M2 F)) = 0
  rwa [Matrix.trace_mul_comm]

/-- `trForm` is conjugation-invariant under `GL₂(F)`. -/
theorem sl2_trForm_conj (g : (M2 F)ˣ) (X Y : M2 F) :
    trForm ((g : M2 F) * X * ((g⁻¹ : (M2 F)ˣ) : M2 F))
      ((g : M2 F) * Y * ((g⁻¹ : (M2 F)ˣ) : M2 F)) = trForm X Y := by
  change Matrix.trace ((g : M2 F) * X * ((g⁻¹ : (M2 F)ˣ) : M2 F) *
      ((g : M2 F) * Y * ((g⁻¹ : (M2 F)ˣ) : M2 F))) = Matrix.trace (X * Y)
  have e : (g : M2 F) * X * ((g⁻¹ : (M2 F)ˣ) : M2 F) *
      ((g : M2 F) * Y * ((g⁻¹ : (M2 F)ˣ) : M2 F)) =
      (g : M2 F) * (X * Y * ((g⁻¹ : (M2 F)ˣ) : M2 F)) := by
    calc (g : M2 F) * X * ((g⁻¹ : (M2 F)ˣ) : M2 F) *
            ((g : M2 F) * Y * ((g⁻¹ : (M2 F)ˣ) : M2 F))
        = (g : M2 F) * X * (((g⁻¹ : (M2 F)ˣ) : M2 F) * (g : M2 F)) * Y *
            ((g⁻¹ : (M2 F)ˣ) : M2 F) := by simp only [mul_assoc]
      _ = (g : M2 F) * (X * Y * ((g⁻¹ : (M2 F)ˣ) : M2 F)) := by
          rw [Units.inv_mul, mul_one]; simp only [mul_assoc]
  rw [e, Matrix.trace_mul_comm, mul_assoc, Units.inv_mul, mul_one]

/-- The regular semisimple set of `𝔰𝔩₂(F)` is open (`det ≠ 0`). -/
theorem sl2_isOpen_regularSet :
    IsOpen {Y : ↥(sl2 : LieSubalgebra F (M2 F)) | IsRegularSS sl2 (Y : M2 F)} := by
  have heq : {Y : ↥(sl2 : LieSubalgebra F (M2 F)) | IsRegularSS sl2 (Y : M2 F)} =
      (fun Y : ↥(sl2 : LieSubalgebra F (M2 F)) => (Y : M2 F).det) ⁻¹' {(0 : F)}ᶜ := by
    ext Y; exact sl2_isRegularSS_iff_det_ne_zero Y
  rw [heq]
  exact isClosed_singleton.isOpen_compl.preimage continuous_subtypeVal.matrix_det

/-- Explicit formula for `ĵ(O_reg, X)` at every regular semisimple `X ∈ 𝔰𝔩₂(F)`:
`2 / (|2|_F √|-det X|_F)` when `-det X` is a square, and `0` otherwise. Proved from
`jHat_regOrbit_split`, `jHat_regOrbit_elliptic` and `jHat_conj_eq_of_isOrbitMeasure`. -/
theorem sl2_jHat_regOrbit_eq (ψ : NontrivialAddChar F)
    (X : ↥(sl2 : LieSubalgebra F (M2 F))) (hdet : (X : M2 F).det ≠ 0) :
    (∀ x : F, -(X : M2 F).det = x ^ 2 →
      jHat (GL2 F) sl2 trForm ψ regOrbit (X : M2 F) =
        ((2 / (absF (2 : F) * Real.sqrt (absF (-(X : M2 F).det))) : ℝ) : ℂ)) ∧
    (¬ IsSquare (-(X : M2 F).det) →
      jHat (GL2 F) sl2 trForm ψ regOrbit (X : M2 F) = 0) := by
  have hG : ∀ g ∈ GL2 F, ∀ Y ∈ (sl2 : LieSubalgebra F (M2 F)),
      (g : M2 F) * Y * ((g⁻¹ : (M2 F)ˣ) : M2 F) ∈ (sl2 : LieSubalgebra F (M2 F)) := by
    intro g _ Y hY
    rw [mem_sl2] at hY ⊢
    rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul, hY]
  have hXr : IsRegularSS sl2 (X : M2 F) := (sl2_isRegularSS_iff_det_ne_zero X).mpr hdet
  obtain ⟨hsplit, hell⟩ := sl2_exists_conj_split_or_elliptic X hdet
  constructor
  · intro x hx
    have hx0 : x ≠ 0 := fun h =>
      hdet (by rw [h, zero_pow two_ne_zero] at hx; exact neg_eq_zero.mp hx)
    obtain ⟨g, hg⟩ := hsplit x hx
    have hconj := jHat_conj_eq_of_isOrbitMeasure (G := GL2 F) (𝔤 := sl2) (b := trForm) ψ hG
      (fun g' _ => sl2_trForm_conj g') sl2_restrictForm_nondegenerate sl2_isOpen_regularSet
      (exists_isOrbitMeasure_regOrbit ψ) (Set.mem_univ g) X.property hXr
    rw [← hconj, hg, jHat_regOrbit_split ψ hx0, hx, absF_pow, Real.sqrt_sq (absF_nonneg x),
      absF_mul]
  · intro hnsq
    obtain ⟨g, hg⟩ := hell hnsq
    have hconj := jHat_conj_eq_of_isOrbitMeasure (G := GL2 F) (𝔤 := sl2) (b := trForm) ψ hG
      (fun g' _ => sl2_trForm_conj g') sl2_restrictForm_nondegenerate sl2_isOpen_regularSet
      (exists_isOrbitMeasure_regOrbit ψ) (Set.mem_univ g) X.property hXr
    rw [← hconj, hg]
    exact jHat_regOrbit_elliptic ψ hnsq one_ne_zero

/-- **(V) On the `𝔰𝔩₂` model, `ĵ(O_reg, ·)` is locally constant on all of `𝔰𝔩₂_reg(F)`**
(consistent with BP Prop 4.1.1(i) and its smoothness clause). -/
theorem sl2_jHat_regOrbit_locallyConstant (ψ : NontrivialAddChar F)
    (X : ↥(sl2 : LieSubalgebra F (M2 F))) (hXr : IsRegularSS sl2 (X : M2 F)) :
    ∀ᶠ Y : ↥(sl2 : LieSubalgebra F (M2 F)) in 𝓝 X,
      jHat (GL2 F) sl2 trForm ψ regOrbit (Y : M2 F) =
        jHat (GL2 F) sl2 trForm ψ regOrbit (X : M2 F) := by
  have hdet : (X : M2 F).det ≠ 0 := (sl2_isRegularSS_iff_det_ne_zero X).mp hXr
  have hd0 : -(X : M2 F).det ≠ 0 := neg_ne_zero.mpr hdet
  have hcont : Continuous (fun Y : ↥(sl2 : LieSubalgebra F (M2 F)) => -(Y : M2 F).det) :=
    continuous_subtypeVal.matrix_det.neg
  by_cases hsq : IsSquare (-(X : M2 F).det)
  · obtain ⟨x, hx⟩ := hsq
    have hx' : -(X : M2 F).det = x ^ 2 := by rw [sq, hx]
    have hU1 : (fun Y : ↥(sl2 : LieSubalgebra F (M2 F)) => -(Y : M2 F).det) ⁻¹'
        {w : F | IsSquare w ∧ w ≠ 0} ∈ 𝓝 X :=
      hcont.continuousAt.preimage_mem_nhds
        (isOpen_isSquare_ne_zero.mem_nhds ⟨⟨x, hx⟩, hd0⟩)
    have hU2 : ∀ᶠ Y : ↥(sl2 : LieSubalgebra F (M2 F)) in 𝓝 X,
        absF (-(Y : M2 F).det) = absF (-(X : M2 F).det) :=
      hcont.continuousAt.eventually (eventually_absF_eq hd0)
    filter_upwards [hU1, hU2] with Y ⟨⟨y, hy⟩, hy0⟩ habs
    have hYdet : (Y : M2 F).det ≠ 0 := fun h => hy0 (by dsimp only; rw [h, neg_zero])
    rw [(sl2_jHat_regOrbit_eq ψ Y hYdet).1 y (by rw [sq]; exact hy),
      (sl2_jHat_regOrbit_eq ψ X hdet).1 x hx', habs]
  · have hU : (fun Y : ↥(sl2 : LieSubalgebra F (M2 F)) => -(Y : M2 F).det) ⁻¹'
        {w : F | ¬ IsSquare w ∧ w ≠ 0} ∈ 𝓝 X :=
      hcont.continuousAt.preimage_mem_nhds
        (isOpen_not_isSquare_ne_zero.mem_nhds ⟨hsq, hd0⟩)
    filter_upwards [hU] with Y ⟨hYnsq, hY0⟩
    have hYdet : (Y : M2 F).det ≠ 0 := fun h => hY0 (by dsimp only; rw [h, neg_zero])
    rw [(sl2_jHat_regOrbit_eq ψ Y hYdet).2 hYnsq, (sl2_jHat_regOrbit_eq ψ X hdet).2 hsq]

/-- **(V) Full `IsLieQuasiCharacter` for `ĵ(O_reg, ·)` on the nonabelian `𝔰𝔩₂` model**, proved
without `bp_prop_4_1_1_i_jHat` or `hc_exists_isOrbitMeasure_isJHat`. -/
theorem sl2_isLieQuasiCharacter_jHat_regOrbit (ψ : NontrivialAddChar F) :
    IsLieQuasiCharacter (GL2 F) sl2 trForm ψ
      (fun Y => jHat (GL2 F) sl2 trForm ψ regOrbit (Y : M2 F)) := by
  have hG : ∀ g ∈ GL2 F, ∀ Y ∈ (sl2 : LieSubalgebra F (M2 F)),
      (g : M2 F) * Y * ((g⁻¹ : (M2 F)ˣ) : M2 F) ∈ (sl2 : LieSubalgebra F (M2 F)) := by
    intro g _ Y hY
    rw [mem_sl2] at hY ⊢
    rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul, hY]
  refine ⟨fun g hg Y Z hY hZ => ?_, fun X hXss => ?_⟩
  · dsimp only
    rw [hZ]
    exact jHat_conj_eq_of_isOrbitMeasure (G := GL2 F) (𝔤 := sl2) (b := trForm) ψ hG
      (fun g' _ => sl2_trForm_conj g') sl2_restrictForm_nondegenerate sl2_isOpen_regularSet
      (exists_isOrbitMeasure_regOrbit ψ) hg Y.property hY.2
  · by_cases hX0 : (X : M2 F) = 0
    · -- At `X = 0`: `ĵ(O_reg, ·)` is its own expansion with `c = δ_{regOrbit}`
      classical
      have hG0 : lieGrpCentralizer (GL2 F) (X : M2 F) = GL2 F := by
        rw [hX0]; exact lieGrpCentralizer_zero (GL2 F)
      have h𝔤0 : lieCentralizer (sl2 : LieSubalgebra F (M2 F)) (X : M2 F) = sl2 := by
        rw [hX0]; exact lieCentralizer_zero sl2
      let O₀ : NilOrbit (lieGrpCentralizer (GL2 F) (X : M2 F))
          (lieCentralizer (sl2 : LieSubalgebra F (M2 F)) (X : M2 F)) :=
        (nilOrbitCongr hG0 h𝔤0).symm regOrbit
      refine ⟨fun O' => if O' = O₀ then 1 else 0,
        (Set.finite_singleton O₀).subset (fun O' hO' => by
          by_contra hne; exact hO' (by simp [show O' ≠ O₀ from hne])),
        Set.univ, Filter.univ_mem, fun Y _ _ _ Z hZ => ?_⟩
      dsimp only
      rw [finsum_eq_single _ O₀ (fun O' hO' => by simp [hO']), ite_eq_left rfl, one_mul, hZ]
      conv_lhs => rw [hX0, zero_add]
      have hcongr := jHat_nilOrbitCongr hG0 h𝔤0 trForm ψ O₀ Y
      simpa [O₀] using hcongr
    · -- Semisimple nonzero `X ∈ sl2` has `det X ≠ 0` (regular semisimple), so `sl2_X = F • X`
      have hdet : (X : M2 F).det ≠ 0 := by
        intro hdet0
        have hsq := sl2_mul_self X
        rw [hdet0, neg_zero, zero_smul] at hsq
        have hnil : IsNilpotent (LinearMap.mulLeft F (X : M2 F)) :=
          ⟨2, by ext M; simp [sq, ← mul_assoc, hsq]⟩
        have h0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hnil hXss
        exact hX0 (by simpa using LinearMap.congr_fun h0 (1 : M2 F))
      have hXr : IsRegularSS sl2 (X : M2 F) := (sl2_isRegularSS_iff_det_ne_zero X).mpr hdet
      -- `trForm` is nondegenerate on `sl2_X = F • X` since `tr(X²) = -2 det X ≠ 0`
      have hndX : (restrictForm (lieCentralizer (sl2 : LieSubalgebra F (M2 F)) (X : M2 F))
          trForm).Nondegenerate := by
        have hL : ∀ Y : ↥(lieCentralizer (sl2 : LieSubalgebra F (M2 F)) (X : M2 F)),
            (∀ Z, restrictForm (lieCentralizer (sl2 : LieSubalgebra F (M2 F)) (X : M2 F))
              trForm Y Z = 0) → Y = 0 := by
          intro Y hY
          obtain ⟨c, hc⟩ := sl2_mem_lieCentralizer_exists_smul X hdet Y.property
          have hXX : Matrix.trace ((X : M2 F) * (X : M2 F)) = -(2 * (X : M2 F).det) := by
            rw [sl2_mul_self X, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
            simp [smul_eq_mul]; ring
          have hYX := hY ⟨X.val, mem_lieCentralizer.mpr ⟨X.property, rfl⟩⟩
          change Matrix.trace (Y.val * (X : M2 F)) = 0 at hYX
          rw [hc, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hXX] at hYX
          have hc0 : c = 0 := (mul_eq_zero.mp hYX).resolve_right
            (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hdet))
          exact Subtype.ext (by simp [hc, hc0])
        refine ⟨hL, fun Z hZ => hL Z fun Y => ?_⟩
        have := hZ Y
        change Matrix.trace ((Y : M2 F) * (Z : M2 F)) = 0 at this
        change Matrix.trace ((Z : M2 F) * (Y : M2 F)) = 0
        rwa [Matrix.trace_mul_comm]
      -- Every element of `sl2_X = F • X` is regular semisimple in `sl2_X`
      have hregX : ∀ Y : ↥(lieCentralizer (sl2 : LieSubalgebra F (M2 F)) (X : M2 F)),
          IsRegularSS (lieCentralizer (sl2 : LieSubalgebra F (M2 F)) (X : M2 F)) (Y : M2 F) := by
        intro Y
        obtain ⟨c, hc⟩ := sl2_mem_lieCentralizer_exists_smul X hdet Y.property
        refine ⟨?_, isLieAbelian_of_le inf_le_left hXr.2⟩
        rw [hc]
        by_cases hc0 : c = 0
        · rw [hc0, zero_smul]; exact isSS_zero F
        · refine ((sl2_isRegularSS_iff_det_ne_zero
              ⟨c • (X : M2 F), sl2.smul_mem c X.property⟩).mpr ?_).1
          change Matrix.det (c • (X : M2 F)) ≠ 0
          rw [Matrix.det_smul, Fintype.card_fin]
          exact mul_ne_zero (pow_ne_zero 2 hc0) hdet
      have hsdX : ∃ μ, IsSelfDual μ
          (restrictForm (lieCentralizer (sl2 : LieSubalgebra F (M2 F)) (X : M2 F)) trForm) ψ :=
        ⟨_, isSelfDual_selfDualHaar_of_nondegenerate _ hndX ψ⟩
      -- Every nilpotent of `sl2_X` is `0`
      haveI : Subsingleton (NilOrbit (lieGrpCentralizer (GL2 F) (X : M2 F))
          (lieCentralizer (sl2 : LieSubalgebra F (M2 F)) (X : M2 F))) := by
        refine ⟨fun O₁ O₂ => ?_⟩
        obtain ⟨⟨Y₁, hY₁m, hY₁n⟩, rfl⟩ := Quotient.exists_rep O₁
        obtain ⟨⟨Y₂, hY₂m, hY₂n⟩, rfl⟩ := Quotient.exists_rep O₂
        have hzero : ∀ Y : M2 F, Y ∈ lieCentralizer (sl2 : LieSubalgebra F (M2 F)) (X : M2 F) →
            IsNilpotent Y → Y = 0 := by
          intro Y hYm hYn
          have hYss := (hregX ⟨Y, hYm⟩).1
          have hpow : ∀ k : ℕ, (LinearMap.mulLeft F Y) ^ k = LinearMap.mulLeft F (Y ^ k) := by
            intro k
            induction k with
            | zero => ext M; simp
            | succ k ih =>
              ext M
              simp [pow_succ', ih]
          have hnil : IsNilpotent (LinearMap.mulLeft F Y) := by
            obtain ⟨k, hk⟩ := hYn
            exact ⟨k, by rw [hpow k, hk]; ext M; simp⟩
          have h0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hnil hYss
          simpa using LinearMap.congr_fun h0 (1 : M2 F)
        exact Quotient.sound ⟨1, (lieGrpCentralizer _ _).one_mem, by
          simp [hzero Y₁ hY₁m hY₁n, hzero Y₂ hY₂m hY₂n]⟩
      -- Local constancy at `X` gives the germ expansion with `c = fun _ => jHat ... X`
      obtain ⟨U, hU, hUX⟩ := (sl2_jHat_regOrbit_locallyConstant ψ X hXr).exists_mem
      obtain ⟨V, hVU, hVopen, hXV⟩ := mem_nhds_iff.mp hU
      obtain ⟨W, hWopen, hWV⟩ := isOpen_induced_iff.mp hVopen
      have hXW : (X : M2 F) ∈ W := by
        have : X ∈ Subtype.val ⁻¹' W := by rw [hWV]; exact hXV
        exact this
      have hcont : Continuous fun Y : M2 F => (X : M2 F) + Y := continuous_const.add continuous_id
      refine ⟨fun _ => jHat (GL2 F) sl2 trForm ψ regOrbit (X : M2 F), Set.toFinite _,
        (fun Y : M2 F => (X : M2 F) + Y) ⁻¹' W,
        hcont.continuousAt.preimage_mem_nhds (by rw [add_zero]; exact hWopen.mem_nhds hXW),
        fun Y hY hYc _ Z hZ => ?_⟩
      have hZV : Z ∈ V := by
        have : Z ∈ Subtype.val ⁻¹' W := by change (Z : M2 F) ∈ W; rw [hZ]; exact hY
        rwa [hWV] at this
      dsimp only
      rw [hUX Z (hVU hZV),
        finsum_eq_single _ (zeroOrbit _ _) (fun O' hO' => (hO' (Subsingleton.elim _ _)).elim),
        jHat_zeroOrbit_eq_one _ _ _ ψ hsdX hregX hYc, mul_one]

/-! ## 5. Compatibility checks with `end_step_of_jHat` and `bp_sqrt_weylDiscLie` -/

/-- Exact signature match: `fun d _ _ => d.jHatQC ψ` discharges the `hqc` hypothesis of
`GGPData.end_step_of_jHat` without any wrapper. -/
example (ψ : NontrivialAddChar F)
    (hvan : ∀ d : GGPData F, ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV → d.JHatVanish ψ) :=
  GGPData.end_step_of_jHat ψ (fun d _ _ => d.jHatQC ψ) hvan

/-- Type-check of joint composition of `jHatQC` and `bp_sqrt_weylDiscLie_mul_locallyBounded`. -/
example (d : GGPData F) (ψ : NontrivialAddChar F)
    (O : NilOrbit (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0))
    (Y : ↥d.lieZero) :
    ∃ U ∈ 𝓝 Y, ∃ C : ℝ, ∀ Z ∈ U, (Z : d.ambient) ∈ regularSetLie d.lieZero →
      Real.sqrt (weylDiscLie d.lieZero (Z : d.ambient)) *
        ‖jHat (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0) d.bilin ψ O (Z : d.ambient)‖ ≤
        C :=
  bp_sqrt_weylDiscLie_mul_locallyBounded d ψ (d.isLieQuasiCharacter_jHat_lieZero ψ ψ O) Y

end GSpinGGP.AxiomRedTeam
