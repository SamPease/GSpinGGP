/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.JHatCentral
import GSpinGGP.TraceFormula.CentreLie
import GSpinGGP.TraceFormula.CentralCharKer
import GSpinGGP.TraceFormula.DescentNbhd
import GSpinGGP.TraceFormula.TorusSliceExp
import GSpinGGP.TraceFormula.CThetaTransport

/-!
# Group germs at `e^X` and Lie germs at `X`

For `X ∈ 𝔤⁰(F)` semisimple and conjugate to a small element, `y = e^X ∈ G(F)`, `θ` on `G(F)`
`χ`-equivariant under `A_G(F)` and `θ'` on `𝔤⁰(F)` with `θ(e^{X'}) = θ'(X')` for `X'` regular near
`X`, the germs of `θ` at `y` and of `θ'` at `X` agree (Thesis §12.4; BP §4.1, §4.5;
Waldspurger 2010 §3.1, `𝔤 = 𝔷 ⊕ 𝔤⁰`):

* centralizers: `𝔤_y = 𝔤_X`, `𝔤⁰_y = 𝔤⁰_X` and `G_y = Z_G(X)`
  (`exists_nhds_commute_expA_conj_iff`);
* nilpotent elements of `𝔤_y` lie in `𝔤⁰` (they are orthogonal to the centre `𝔷`);
* `χ = 1` on `e^Z ∈ A_G(F)` for `Z` near `0`, in particular on `e^{𝔷}`;
* `exists_nhds_hasGermExpansion_of_lie`: the local expansion of `θ'` at `X` gives one of `θ` at
  `y`;
* `exists_isOrbitMeasure_isJHat_of_mem_nilReg`: regular orbits of `𝔤⁰_X` carry a genuine `ĵ`
  (a consequence of the uniqueness axiom `germLie_unique_SO`, not a construction);
* `exists_nhds_germ_eq_germLie0_of_regular`, `exists_nhds_germ_eq_germLie0`: the germs agree
  (the equivariance of `θ` is only needed at points `e^{X'}`, `X'` regular).
-/

noncomputable section

open MeasureTheory Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

section General

variable {A : Type*} [Ring A] [Algebra F A]

/-- An idempotent is semisimple (it is killed by the squarefree `X (X − 1)`). -/
theorem isSS_of_isIdempotentElem {e : A} (he : IsIdempotentElem e) : IsSS F e := by
  unfold IsSS
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := (Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C 1)) ?_ ?_
  · refine (Polynomial.Separable.mul (Polynomial.separable_X_sub_C)
      (Polynomial.separable_X_sub_C) ?_).squarefree
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (by simp)
  · ext w
    simp [mul_sub, he.eq, ← mul_assoc]

/-- Elements with the same commutant have the same centralizer in `𝔤`. -/
theorem lieCentralizer_eq_of_commute_iff {𝔤 : LieSubalgebra F A} {a b : A}
    (h : ∀ W : A, Commute W a ↔ Commute W b) : lieCentralizer 𝔤 a = lieCentralizer 𝔤 b := by
  ext W
  rw [mem_lieCentralizer, mem_lieCentralizer]
  exact and_congr_right fun _ => ⟨fun hW => ((h W).mp (Commute.symm hW)).symm.eq,
    fun hW => ((h W).mpr (Commute.symm hW)).symm.eq⟩

/-- `G_y = Z_G(X)` when `y` and `X` have the same commutant. -/
theorem grpCentralizer_eq_lieGrpCentralizer {G : Subgroup Aˣ} {y : Aˣ} {X : A}
    (h : ∀ W : A, Commute W (y : A) ↔ Commute W X) :
    grpCentralizer G y = lieGrpCentralizer G X := by
  ext u
  change u ∈ G ∧ u ∈ Subgroup.centralizer {y} ↔ u ∈ G ∧ (u : A) * X = X * u
  rw [Subgroup.mem_centralizer_singleton_iff]
  refine and_congr_right fun _ => ⟨fun hu => ((h u).mp ?_).eq, fun hu => ?_⟩
  · have := congrArg Units.val hu
    rw [Units.val_mul, Units.val_mul] at this
    exact this
  · have := ((h u).mpr hu).eq
    exact Units.ext (by rw [Units.val_mul, Units.val_mul]; exact this)

end General

namespace GGPData

variable (d : GGPData F)

/-- The elements `cenAlg w` of the centre `𝔷` are semisimple. -/
theorem isSS_cenAlg (w : F × F) : IsSS F (d.cenAlg w) := by
  have e : d.cenAlg w = algebraMap F d.ambient w.1 * ((1 : CliffordAlgebra d.QW), 0) +
      algebraMap F d.ambient w.2 * ((0 : CliffordAlgebra d.QW), 1) := by
    ext <;> simp
  have h1 : IsIdempotentElem (((1 : CliffordAlgebra d.QW), (0 : CliffordAlgebra d.QV)) :
      d.ambient) := by
    simp [IsIdempotentElem]
  have h2 : IsIdempotentElem (((0 : CliffordAlgebra d.QW), (1 : CliffordAlgebra d.QV)) :
      d.ambient) := by
    simp [IsIdempotentElem]
  have hs : ∀ (c : F) (e : d.ambient), IsSS F e → IsSS F (algebraMap F d.ambient c * e) := by
    intro c e he
    unfold IsSS at he ⊢
    have hL : LinearMap.mulLeft F (algebraMap F d.ambient c * e) = c • LinearMap.mulLeft F e :=
      LinearMap.ext fun v => by simp [Algebra.smul_def]
    rw [hL]
    exact Module.End.IsSemisimple_smul c he
  rw [e]
  refine isSS_add_of_commute ?_ (hs _ _ (isSS_of_isIdempotentElem h1))
    (hs _ _ (isSS_of_isIdempotentElem h2))
  show _ * _ = _ * _
  ext <;> simp

/-- **Nilpotent elements of `𝔤` lie in `𝔤⁰`**: write `N = Z + N₀` with `Z ∈ 𝔷`, `N₀ ∈ 𝔤⁰`; for
`Z' ∈ 𝔷`, `b(N, Z') = 0` (`N Z'` is nilpotent) and `b(N₀, Z') = 0` (`𝔷 ⊥ 𝔤⁰`), so `Z ⊥ 𝔷`, hence
`Z = 0` (`b` is nondegenerate on `𝔷`). -/
theorem mem_lie0_of_isNilpotent {N : d.ambient} (hN : N ∈ d.lie) (hn : IsNilpotent N) :
    N ∈ d.lie0 := by
  have h0 := d.sub_cenAlg_cenCoord_mem_lie0 hN
  set Z := d.cenAlg (d.cenCoord N)
  have hZ : Z = 0 := by
    refine d.eq_zero_of_mem_lieCenter_of_bilin_eq_zero (d.cenAlg_mem_lieCenter _) fun Z' hZ' => ?_
    have h1 : d.bilin N Z' = 0 := by
      rw [GGPData.bilin_apply, ← d.commute_of_mem_lieCenter hZ' N, ← GGPData.bilin_apply]
      exact bilin_eq_zero_of_commute_of_isNilpotent d (d.commute_of_mem_lieCenter hZ' N) hn
    have h2 : d.bilin (N - Z) Z' = 0 := d.bilin_lie0_lieCenter h0 hZ'
    rw [map_sub, LinearMap.sub_apply, h1, zero_sub, neg_eq_zero] at h2
    exact h2
  rw [hZ, sub_zero] at h0
  exact h0

/-- **`χ = 1` on `e^Z ∈ A_G(F)` for `Z` near `0`**: `ker χ` is open in `A_G(F)`, whose topology is
induced from `(C(W) × C(V))^×`, and `a = e^Z`, `a⁻¹ = e^{−Z}` are near `1` together. -/
theorem eventually_centralChar_expA (χ : CentralCharOn d) :
    ∀ᶠ Z in 𝓝 (0 : d.ambient), ∀ a : ↥d.AG,
      (((a : ↥d.G) : d.ambientˣ) : d.ambient) = expA F Z → χ.toHom a = 1 := by
  let _ := isTopologicalRing_of_moduleTopology F d.ambient
  have hind : Topology.IsInducing (fun a : ↥d.AG => ((a : ↥d.G) : d.ambientˣ)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  obtain ⟨V, hVo, hV⟩ := hind.isOpen_iff.mp χ.isOpen_ker
  have h1V : (1 : d.ambientˣ) ∈ V := by
    have : (1 : ↥d.AG) ∈ (fun a : ↥d.AG => ((a : ↥d.G) : d.ambientˣ)) ⁻¹' V := by
      rw [hV]; exact χ.toHom.ker.one_mem
    simpa using this
  have hVn : V ∈ 𝓝 (1 : d.ambientˣ) := hVo.mem_nhds h1V
  rw [Units.isEmbedding_embedProduct.isInducing.nhds_eq_comap] at hVn
  obtain ⟨T, hT, hTV⟩ := Filter.mem_comap.mp hVn
  have hc : Tendsto (fun Z : d.ambient => (expA F Z, MulOpposite.op (expA F (-Z))))
      (𝓝 0) (𝓝 (Units.embedProduct d.ambient 1)) := by
    have he := continuousAt_expA_at_zero F (A := d.ambient)
    have hzn : Tendsto (fun Z : d.ambient => -Z) (𝓝 0) (𝓝 0) := by
      have := (continuous_neg (G := d.ambient)).tendsto 0
      rwa [neg_zero] at this
    have h1 := he.tendsto
    have h2 := he.tendsto.comp hzn
    rw [expA_zero_eq_one] at h1 h2
    simp only [Units.embedProduct_apply, Units.val_one, inv_one, MulOpposite.op_one]
    exact h1.prodMk_nhds (MulOpposite.continuous_op.tendsto 1 |>.comp h2)
  obtain ⟨U, hU, hinv⟩ := expA_mul_expA_neg F (A := d.ambient)
  filter_upwards [hc hT, hU] with Z hZT hZU a ha
  have hai : (((a : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) = expA F (-Z) := by
    have h := hinv _ hZU
    rw [← ha] at h
    exact Units.inv_eq_of_mul_eq_one_right h
  have hmem : ((a : ↥d.G) : d.ambientˣ) ∈ V := by
    apply hTV
    simp only [Set.mem_preimage, Units.embedProduct_apply]
    rw [ha, hai]
    exact hZT
  have : a ∈ (fun a : ↥d.AG => ((a : ↥d.G) : d.ambientˣ)) ⁻¹' V := hmem
  rw [hV] at this
  exact this

/-- **`χ = 1` on `e^{𝔷}` near `0`**: for `w` near `0`, every `a ∈ A_G(F)` with value `e^{cenAlg w}`
has `χ(a) = 1` (`eventually_centralChar_expA`). -/
theorem eventually_centralChar_expA_cenAlg (χ : CentralCharOn d) :
    ∀ᶠ w in 𝓝 (0 : F × F), ∀ a : ↥d.AG,
      (((a : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (d.cenAlg w) → χ.toHom a = 1 :=
  (d.continuous_cenAlg.tendsto' 0 0 (map_zero _)).eventually (d.eventually_centralChar_expA χ)

/-- **Transport of local expansions from `X ∈ 𝔤⁰` to `y = e^X ∈ G`** (Thesis §12.4; BP §4.1).
There is a neighbourhood `ω₀` of `0` (independent of the additive character `ψ`) such that: let `θ`
on `G(F)` be `χ`-equivariant under `A_G(F)`, `θ'` on `𝔤⁰(F)` with `θ(g) = θ'(X')` whenever `X' ∈ ω`
is regular and `g = e^{X'}` (`ω ⊆ 𝔤⁰(F)` open), `X ∈ ω` semisimple and conjugate to an element of
`ω₀`, `c'` a local expansion of `θ'` at `X`, and `y = e^X`.  Then any `c` on `Nil(𝔤_y)` with finite
support whose expansion agrees with that of `c'` under `Y ↦ Y₀ = Y − z(Y)` (`z(Y)` the
`𝔷`-component) is a local expansion of `θ` at `y`.

For `Y ∈ 𝔤_y` small and regular, `Y = z + Y₀` with `z ∈ 𝔷`, `Y₀ ∈ 𝔤⁰_X` regular in `𝔤⁰_X`;
`y e^Y = e^z e^{X + Y₀}` with `e^z ∈ A_G(F)` and `χ(e^z) = 1`, and `X + Y₀ ∈ ω` is regular in
`𝔤⁰`, so `θ(y e^Y) = θ'(X + Y₀) = Σ c'_{O'} ĵ(O', Y₀)`. -/
theorem exists_nhds_forall_hasGermExpansion_of_lie (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ψ : NontrivialAddChar F) (ω : Set ↥d.lieZero), IsOpen ω →
      ∀ (θ : ↥d.G → ℂ) (θ' : ↥d.lieZero → ℂ),
        (∀ X ∈ ω, IsRegularSS d.lieZero (X : d.ambient) → ∀ (a : ↥d.AG) (g : ↥d.G),
          ((g : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieZero) : d.ambient) →
          θ ((a : ↥d.G) * g) = (((χ.toHom a)⁻¹ : Circle) : ℂ) * θ g) →
        (∀ X ∈ ω, IsRegularSS d.lieZero (X : d.ambient) → ∀ g : ↥d.G,
          ((g : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieZero) : d.ambient) → θ g = θ' X) →
        ∀ X ∈ ω, IsSS F ((X : ↥d.lieZero) : d.ambient) →
        ∀ (u : d.ambientˣ), ∀ X₁ ∈ ω₀,
          ((X : ↥d.lieZero) : d.ambient) = (u : d.ambient) * X₁ * ((u⁻¹ : d.ambientˣ) : d.ambient) →
        ∀ c', HasGermExpansionLie d.G d.lieZero d.bilin ψ θ' (X : d.ambient) c' →
        ∀ y : ↥d.G, ((y : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieZero) : d.ambient) →
        ∀ c : NilOrbit (grpCentralizer d.G y)
            (lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient)) → ℂ,
          (Function.support c).Finite →
          (∀ Y ∈ lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient),
            IsRegularSS (lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient)) Y →
            ∑ᶠ O, c O * jHat (grpCentralizer d.G y)
                (lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient)) d.bilin ψ O Y =
              ∑ᶠ O', c' O' * jHat (lieGrpCentralizer d.G (X : d.ambient))
                (lieCentralizer d.lieZero (X : d.ambient)) d.bilin ψ O'
                (Y - d.cenAlg (d.cenCoord Y))) →
          HasGermExpansion d.G d.lie d.bilin ψ θ y c := by
  letI := isTopologicalRing_of_moduleTopology F d.ambient
  obtain ⟨Uc, hUc, hcomm⟩ := exists_nhds_commute_expA_conj_iff F (A := d.ambient)
  obtain ⟨Ua, hUa, hadd⟩ := expA_add_of_commute F (A := d.ambient)
  refine ⟨Uc ∩ Ua, inter_mem hUc hUa, fun ψ ω hω θ θ' hθχ hθθ' X hXω hXss u X₁ hX₁ hXu c' hc' y hy
    c hcfin hmatch => ?_⟩
  set Xa : d.ambient := ((X : ↥d.lieZero) : d.ambient) with hXa
  set ya : d.ambient := ((y : d.ambientˣ) : d.ambient) with hya
  -- `y` and `X` have the same commutant
  have hyX : ∀ W : d.ambient, Commute W ya ↔ Commute W Xa := by
    intro W
    show Commute W ya ↔ _
    rw [hy, hXu]
    exact hcomm u X₁ hX₁.1 W
  obtain ⟨-, ω', hω', hexp'⟩ := hc'
  -- neighbourhoods of `0` for `Y₀`
  have hN1 : {Y₀ : d.ambient | ∀ h : Xa + Y₀ ∈ d.lieZero, (⟨Xa + Y₀, h⟩ : ↥d.lieZero) ∈ ω} ∈
      𝓝 (0 : d.ambient) := by
    obtain ⟨t, ht, htω⟩ := isOpen_induced_iff.mp hω
    have hXt : Xa ∈ t := by
      have : X ∈ Subtype.val ⁻¹' t := by rw [htω]; exact hXω
      exact this
    have hcont : Continuous fun Y₀ : d.ambient => Xa + Y₀ := continuous_const.add continuous_id
    have h1 : (fun Y₀ : d.ambient => Xa + Y₀) ⁻¹' t ∈ 𝓝 (0 : d.ambient) :=
      hcont.continuousAt.preimage_mem_nhds (by rw [add_zero]; exact ht.mem_nhds hXt)
    filter_upwards [h1] with Y₀ hY₀ h
    have : (⟨Xa + Y₀, h⟩ : ↥d.lieZero) ∈ Subtype.val ⁻¹' t := hY₀
    rwa [htω] at this
  obtain ⟨Ur, hUr, hreg⟩ := exists_nhds_isRegularSS_add F d.lieZero hXss
  have hN3 : {Y₀ : d.ambient | ((u⁻¹ : d.ambientˣ) : d.ambient) * Y₀ * (u : d.ambient) ∈ Ua} ∈
      𝓝 (0 : d.ambient) := by
    have hcont : Continuous fun Y₀ : d.ambient =>
        ((u⁻¹ : d.ambientˣ) : d.ambient) * Y₀ * (u : d.ambient) :=
      (continuous_const.mul continuous_id).mul continuous_const
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using hUa)
  set N := {Y₀ : d.ambient | ∀ h : Xa + Y₀ ∈ d.lieZero, (⟨Xa + Y₀, h⟩ : ↥d.lieZero) ∈ ω} ∩ Ur ∩
    {Y₀ : d.ambient | ((u⁻¹ : d.ambientˣ) : d.ambient) * Y₀ * (u : d.ambient) ∈ Ua} ∩ ω' ∩ Ua
  have hN : N ∈ 𝓝 (0 : d.ambient) := inter_mem (inter_mem (inter_mem (inter_mem hN1 hUr) hN3) hω')
      hUa
  -- the central part
  have hWgood := (d.eventually_expA_cenAlg).and (d.eventually_centralChar_expA_cenAlg χ)
  have hzc : Tendsto (fun w : F × F => d.cenAlg w) (𝓝 0) (𝓝 0) := by
    have := d.continuous_cenAlg.tendsto (0 : F × F)
    rwa [map_zero] at this
  have hWgood' := hWgood.and (hzc hUa)
  -- the neighbourhood of `0` for `Y`
  have hq : Tendsto d.cenCoord (𝓝 0) (𝓝 0) := by
    have := d.continuous_cenCoord.tendsto (0 : d.ambient)
    rwa [d.cenCoord_zero] at this
  have hp : Tendsto (fun Y : d.ambient => Y - d.cenAlg (d.cenCoord Y)) (𝓝 0) (𝓝 0) := by
    exact (continuous_id.sub (d.continuous_cenAlg.comp d.continuous_cenCoord)).tendsto'
      (0 : d.ambient) 0 (by simp [d.cenCoord_zero])
  refine ⟨hcfin, _, inter_mem (hq hWgood') (hp hN), fun Y hYω hY hYreg y' hy' => ?_⟩
  obtain ⟨⟨⟨-, a, haAG, ha⟩, hχa⟩, hZUa⟩ := hYω.1
  have hY0N := hYω.2
  set w := d.cenCoord Y with hw
  set Z := d.cenAlg w with hZ
  set Y₀ := Y - Z with hY₀
  have hZc : ∀ b : d.ambient, Commute Z b := d.cenAlg_commute w
  have hYZ : Y = Z + Y₀ := by rw [hY₀, add_sub_cancel]
  obtain ⟨hYlie, hYy⟩ := mem_lieCentralizer.mp hY
  have hY0lie0 : Y₀ ∈ d.lie0 := d.sub_cenAlg_cenCoord_mem_lie0 hYlie
  have hY0X : Commute Y₀ Xa := by
    refine (hyX Y₀).mp ?_
    have h1 : Commute Y ya := hYy.symm
    have h2 : Commute Z ya := hZc ya
    exact h1.sub_left h2
  have hY0m : Y₀ ∈ lieCentralizer d.lieZero Xa := mem_lieCentralizer.mpr ⟨hY0lie0, hY0X.eq.symm⟩
  have hle : lieCentralizer d.lieZero Xa ≤ lieCentralizer d.lie ya := fun W hW => by
    obtain ⟨hW0, hWX⟩ := mem_lieCentralizer.mp hW
    exact mem_lieCentralizer.mpr ⟨d.lieZero_le_lie hW0, ((hyX W).mpr (Commute.symm hWX)).symm.eq⟩
  have hY0reg : IsRegularSS (lieCentralizer d.lieZero Xa) Y₀ := by
    refine isRegularSS_of_central_add hle hZc ?_ (hYZ ▸ hYreg)
    rw [hZ, ← map_neg]
    exact d.isSS_cenAlg _
  have hXY0 : Xa + Y₀ ∈ d.lieZero := d.lieZero.add_mem X.2 hY0lie0
  obtain ⟨⟨⟨hNω, hNr⟩, hN3'⟩, hNω'⟩ := hY0N.1
  have hNa : Y₀ ∈ Ua := hY0N.2
  have hXY0reg : IsRegularSS d.lieZero (Xa + Y₀) := hreg Y₀ hNr hY0m hY0reg
  -- `e^{X + Y₀} = e^X e^{Y₀}`, conjugating to `X₁` small
  have hexpXY : expA F (Xa + Y₀) = expA F Xa * expA F Y₀ := by
    set Y' := ((u⁻¹ : d.ambientˣ) : d.ambient) * Y₀ * (u : d.ambient)
    have hY0' : Y₀ = (u : d.ambient) * Y' * ((u⁻¹ : d.ambientˣ) : d.ambient) := by
      simp [Y', mul_assoc]
    have hcY : Commute X₁ Y' := by
      have h := hY0X.symm
      rw [hXu, hY0'] at h
      rw [commute_units_conj_iff] at h
      simpa [mul_assoc] using h
    have hsum : Xa + Y₀ = (u : d.ambient) * (X₁ + Y') * ((u⁻¹ : d.ambientˣ) : d.ambient) := by
      rw [hXu, hY0', mul_add, add_mul]
    rw [hsum, expA_units_conj, hadd X₁ hX₁.2 Y' hN3' hcY, hXu, expA_units_conj, hY0',
      expA_units_conj]
    simp [mul_assoc]
  -- `e^Y = e^z e^{Y₀}`
  have hexpY : expA F Y = expA F Z * expA F Y₀ := by
    rw [hYZ]
    exact hadd Z hZUa Y₀ hNa (hZc Y₀)
  -- `y' = a · e^{X + Y₀}`
  have hval : ((y' : d.ambientˣ) : d.ambient) =
      (((a : ↥d.G) : d.ambientˣ) : d.ambient) * expA F (Xa + Y₀) := by
    have hcz : Commute (expA F Z) (expA F Xa) := commute_expA_of_commute (F := F) (hZc _).symm
        |>.symm
    rw [hy']
    show ya * _ = _
    rw [hy, hexpY, ha, hexpXY, ← mul_assoc, ← mul_assoc, hcz.eq]
  set g' : ↥d.G := a⁻¹ * y'
  have hg' : ((g' : d.ambientˣ) : d.ambient) = expA F (Xa + Y₀) := by
    have : ((g' : d.ambientˣ) : d.ambient) =
        ((((a : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) * ((y' : d.ambientˣ) : d.ambient)
            :=
      rfl
    rw [this, hval, ← mul_assoc, Units.inv_mul, one_mul]
  have hyg : y' = ((⟨a, haAG⟩ : ↥d.AG) : ↥d.G) * g' := by
    simp [g']
  rw [hyg, hθχ ⟨Xa + Y₀, hXY0⟩ (hNω hXY0) hXY0reg ⟨a, haAG⟩ g' hg', hχa _ ha, inv_one,
    Circle.coe_one, one_mul,
    hθθ' ⟨Xa + Y₀, hXY0⟩ (hNω hXY0) hXY0reg g' hg',
    hexp' Y₀ hNω' hY0m hY0reg ⟨Xa + Y₀, hXY0⟩ rfl]
  exact (hmatch Y hY hYreg).symm

variable (ψ : NontrivialAddChar F)

/-- **Transport of local expansions from `X ∈ 𝔤⁰` to `y = e^X ∈ G`** for a fixed additive character
`ψ` (`exists_nhds_forall_hasGermExpansion_of_lie`; Thesis §12.4; BP §4.1). -/
theorem exists_nhds_hasGermExpansion_of_lie (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero), IsOpen ω →
      ∀ (θ : ↥d.G → ℂ) (θ' : ↥d.lieZero → ℂ),
        (∀ X ∈ ω, IsRegularSS d.lieZero (X : d.ambient) → ∀ (a : ↥d.AG) (g : ↥d.G),
          ((g : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieZero) : d.ambient) →
          θ ((a : ↥d.G) * g) = (((χ.toHom a)⁻¹ : Circle) : ℂ) * θ g) →
        (∀ X ∈ ω, IsRegularSS d.lieZero (X : d.ambient) → ∀ g : ↥d.G,
          ((g : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieZero) : d.ambient) → θ g = θ' X) →
        ∀ X ∈ ω, IsSS F ((X : ↥d.lieZero) : d.ambient) →
        ∀ (u : d.ambientˣ), ∀ X₁ ∈ ω₀,
          ((X : ↥d.lieZero) : d.ambient) = (u : d.ambient) * X₁ * ((u⁻¹ : d.ambientˣ) : d.ambient) →
        ∀ c', HasGermExpansionLie d.G d.lieZero d.bilin ψ θ' (X : d.ambient) c' →
        ∀ y : ↥d.G, ((y : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieZero) : d.ambient) →
        ∀ c : NilOrbit (grpCentralizer d.G y)
            (lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient)) → ℂ,
          (Function.support c).Finite →
          (∀ Y ∈ lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient),
            IsRegularSS (lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient)) Y →
            ∑ᶠ O, c O * jHat (grpCentralizer d.G y)
                (lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient)) d.bilin ψ O Y =
              ∑ᶠ O', c' O' * jHat (lieGrpCentralizer d.G (X : d.ambient))
                (lieCentralizer d.lieZero (X : d.ambient)) d.bilin ψ O'
                (Y - d.cenAlg (d.cenCoord Y))) →
          HasGermExpansion d.G d.lie d.bilin ψ θ y c := by
  obtain ⟨ω₀, hω₀, h⟩ := d.exists_nhds_forall_hasGermExpansion_of_lie χ
  exact ⟨ω₀, hω₀, h ψ⟩


omit ψ in
/-- The elements of the centre `𝔷` are semisimple. -/
theorem isSS_of_mem_lieCenter {Z : d.ambient} (hZ : Z ∈ d.lieCenter) : IsSS F Z := by
  have h0 : Z - d.cenAlg (d.cenCoord Z) = 0 :=
    (Submodule.disjoint_def.1 d.disjoint_lieCenter_lie0) _
      (sub_mem hZ (d.cenAlg_mem_lieCenter _)) (d.sub_cenAlg_cenCoord_mem_lie0 (d.lieCenter_le_lie
          hZ))
  rw [sub_eq_zero.mp h0]
  exact d.isSS_cenAlg _

omit ψ in
/-- The trace form is invariant: `b([X, Y], Z) = b(X, [Y, Z])`. -/
theorem bilin_lie_invariant (X Y Z : d.ambient) :
    d.bilin (X * Y - Y * X) Z = d.bilin X (Y * Z - Z * Y) := by
  have key : d.bilin (Y * X) Z = d.bilin X (Z * Y) := by
    rw [GGPData.bilin_apply, mul_assoc, LinearMap.mulLeft_mul, ← Module.End.mul_eq_comp,
      LinearMap.trace_mul_comm, Module.End.mul_eq_comp, ← LinearMap.mulLeft_mul, mul_assoc,
      ← GGPData.bilin_apply]
  rw [map_sub, LinearMap.sub_apply, map_sub, key]
  congr 1
  simp only [GGPData.bilin_apply, mul_assoc]

omit ψ in
/-- The trace form is nondegenerate on `𝔤⁰_D` for semisimple `D ∈ 𝔤⁰`. -/
theorem restrictForm_lieCentralizer_lieZero_nondegenerate {D : d.ambient} (hD : D ∈ d.lieZero)
    (hss : IsSS F D) : (restrictForm (lieCentralizer d.lieZero D) d.bilin).Nondegenerate :=
  restrictForm_lieCentralizer_nondegenerate_of_isSS d.restrictForm_lieZero_nondegenerate
    d.bilin_lie_invariant hD (LieAlgebra.ad_isSemisimple_of_isSemisimple_mulLeft hss)

/-- **Regular orbits carry a genuine `ĵ`** (on `𝔤⁰_D`, `D` semisimple): if `θ'` has a local
expansion at `D` and `O ∈ Nil_reg(𝔤⁰_D)`, the orbit measure of `O` and a function representing its
Fourier transform exist.  Otherwise `ĵ(O, ·) = 0` on the regular set
(`jHat_eq_zero_of_not_exists`), so changing the coefficient of `O` gives a second expansion,
against the uniqueness of regular coefficients (`germLie0_unique`).

This existence is not a construction: it is a consequence of the uniqueness axiom
`germLie_unique_SO` (see its docstring), which is where Harish-Chandra's orbit measures enter.
The hypothesis on `θ'` is stated because the callers have it; it is not essential (`θ' = 0` has
the expansion with coefficients `0`). -/
theorem exists_isOrbitMeasure_isJHat_of_mem_nilReg (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) {θ' : ↥d.lieZero → ℂ} {D : d.ambient} (hD : D ∈ d.lieZero)
    (hss : IsSS F D) {c' : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D) → ℂ}
    (hc' : HasGermExpansionLie d.G d.lieZero d.bilin ψ θ' D c')
    {O : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D)}
    (hO : O ∈ NilReg (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D)) :
    (∃ μ, IsOrbitMeasure (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D) d.bilin ψ O μ) ∧
      ∃ j, IsJHat (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D) d.bilin ψ O j := by
  classical
  by_contra hbad
  have hj0 : ∀ Y, Y ∈ lieCentralizer d.lieZero D → IsRegularSS (lieCentralizer d.lieZero D) Y →
      jHat (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D) d.bilin ψ O Y = 0 :=
    fun Y hY hYr => jHat_eq_zero_of_not_exists ψ
      (d.restrictForm_lieCentralizer_lieZero_nondegenerate hD hss)
      (d.isOpen_setOf_isRegularSS_lieCentralizer_lieZero hD hss) hbad hY hYr
  set c'' := Function.update c' O (c' O + 1)
  obtain ⟨hfin, ω, hω, hexp⟩ := hc'
  have hc'' : HasGermExpansionLie d.G d.lieZero d.bilin ψ θ' D c'' := by
    refine ⟨(hfin.insert O).subset fun O₁ hO₁ => ?_, ω, hω, fun Y hYω hY hYr Z hZ => ?_⟩
    · by_cases h : O₁ = O
      · exact Or.inl h
      · right
        simpa [c'', Function.update_of_ne h] using hO₁
    · rw [hexp Y hYω hY hYr Z hZ]
      refine finsum_congr fun O₁ => ?_
      by_cases h : O₁ = O
      · subst h; rw [hj0 Y hY hYr, mul_zero, mul_zero]
      · simp [c'', Function.update_of_ne h]
  have := d.germLie0_unique ψ hW hV θ' hD hss c'' c' hc'' ⟨hfin, ω, hω, hexp⟩ O hO
  simp [c''] at this

/-- **Group germ at `e^X` = Lie germ at `X`** (Thesis §12.4; BP §4.1, §4.5; Waldspurger 2010 §3.1).
For `W`, `V` not hyperbolic planes there is a neighbourhood `ω₀` of `0` such that: let `ω ⊆ 𝔤⁰(F)`
be open and conjugation-small for `ω₀`, `θ` on `G(F)` with `θ(a g) = χ(a)⁻¹ θ(g)` on `A_G(F)`, `θ'`
on `𝔤⁰(F)` with `θ(g) = θ'(X')` for `X' ∈ ω` regular and `g = e^{X'}`; let `X ∈ ω` be semisimple,
`θ'` have a local expansion at `X`, and `y = e^X`.  Then `c_{θ,O}(y) = c_{θ',O'}(X)` for nilpotent
orbits `O` of `𝔤_y` and `O'` of `𝔤⁰_X` with the same elements.

`𝔤_y = 𝔷 ⊕ 𝔤⁰_X`, `G_y = Z_G(X)`, and the nilpotent orbits of `𝔤_y` are those of `𝔤⁰_X`
(`exists_nilOrbitEquiv_of_le`, `mem_lie0_of_isNilpotent`), with the same regular ones.  On orbits
with a genuine `ĵ`, `ĵ_{𝔤_y}(O, z + Y₀) = ĵ_{𝔤⁰_X}(O', Y₀)` (`jHat_eq_of_central`); the local
expansion of `θ'` at `X` with the coefficients of the other orbits set to `0` is then a local
expansion of `θ` at `y` (`exists_nhds_hasGermExpansion_of_lie`).  Regular orbits carry a genuine
`ĵ` (`exists_isOrbitMeasure_isJHat_of_mem_nilReg`), and germs are the coefficients of any local
expansion (`germ_unique`, `germLie0_unique`). -/
theorem exists_nhds_germ_eq_germLie0_of_regular (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero), IsOpen ω → d.IsConjSmall ω₀ ω →
      ∀ (θ : ↥d.G → ℂ) (θ' : ↥d.lieZero → ℂ),
        (∀ X ∈ ω, IsRegularSS d.lieZero (X : d.ambient) → ∀ (a : ↥d.AG) (g : ↥d.G),
          ((g : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieZero) : d.ambient) →
          θ ((a : ↥d.G) * g) = (((χ.toHom a)⁻¹ : Circle) : ℂ) * θ g) →
        (∀ X ∈ ω, IsRegularSS d.lieZero (X : d.ambient) → ∀ g : ↥d.G,
          ((g : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieZero) : d.ambient) → θ g = θ' X) →
        ∀ X ∈ ω, IsSS F ((X : ↥d.lieZero) : d.ambient) →
          (∃ c, HasGermExpansionLie d.G d.lieZero d.bilin ψ θ' (X : d.ambient) c) →
          ∀ y : ↥d.G, ((y : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieZero) : d.ambient) →
          ∀ (O : NilOrbit (grpCentralizer d.G (y : d.ambientˣ))
                (lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient)))
            (O' : NilOrbit (lieGrpCentralizer d.G (X : d.ambient))
                (lieCentralizer d.lieZero (X : d.ambient))),
            (Subtype.val '' nilOrbitSet O : Set d.ambient) = Subtype.val '' nilOrbitSet O' →
            germ d.G d.lie d.bilin ψ θ y O = d.germLie0 ψ θ' (X : d.ambient) O' := by
  classical
  obtain ⟨ω₁, hω₁, hexp⟩ := d.exists_nhds_hasGermExpansion_of_lie ψ χ
  obtain ⟨Uc, hUc, hcomm⟩ := exists_nhds_commute_expA_conj_iff F (A := d.ambient)
  obtain ⟨Us, hUs, hssexp⟩ := exists_nhds_isSS_expA F (A := d.ambient)
  refine ⟨ω₁ ∩ Uc ∩ Us, inter_mem (inter_mem hω₁ hUc) hUs,
    fun ω hω hsmall θ θ' hθχ hθθ' X hXω hXss ⟨c', hc'⟩ y hy O O' hOO' => ?_⟩
  obtain ⟨g, X₁, hX₁, hXg⟩ := hsmall X hXω
  set u : d.ambientˣ := (g : d.ambientˣ)
  have hXu : ((X : ↥d.lieZero) : d.ambient) =
      (u : d.ambient) * X₁ * ((u⁻¹ : d.ambientˣ) : d.ambient) := hXg
  -- centralizers
  have hyX : ∀ W : d.ambient, Commute W ((y : d.ambientˣ) : d.ambient) ↔
      Commute W ((X : ↥d.lieZero) : d.ambient) := by
    intro W
    rw [hy, hXu]
    exact hcomm u X₁ hX₁.1.2 W
  have hG : grpCentralizer d.G (y : d.ambientˣ) = lieGrpCentralizer d.G (X : d.ambient) :=
    grpCentralizer_eq_lieGrpCentralizer hyX
  have h𝔪 : lieCentralizer d.lieZero (X : d.ambient) =
      lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient) :=
    (lieCentralizer_eq_of_commute_iff hyX).symm
  -- `y` is semisimple
  have hyss : IsSS F ((y : d.ambientˣ) : d.ambient) := by
    have hX₁ss : IsSS F X₁ := by rw [hXu] at hXss; exact (isSS_units_conj u X₁).mp hXss
    rw [hy, hXu, expA_units_conj]
    exact (isSS_units_conj u _).mpr (hssexp X₁ hX₁.2 hX₁ss)
  -- the setting of `jHat_eq_of_central`: `𝔥 = 𝔤_y`, `𝔪 = 𝔤⁰_y`, `𝔷`
  have hsum := d.lieCentralizer_lie_eq_lieCenter_sup ((y : d.ambientˣ) : d.ambient)
  have hdisj := d.disjoint_lieCenter_lieCentralizer_lieZero ((y : d.ambientˣ) : d.ambient)
  have hcen : ∀ Z ∈ d.lieCenter, ∀ a : d.ambient, Commute Z a :=
    fun Z hZ a => d.commute_of_mem_lieCenter hZ a
  have horth : ∀ Z ∈ d.lieCenter, ∀ Y ∈ (lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient)),
      d.bilin Z Y = 0 := fun Z hZ Y hY => by
    rw [GGPData.bilin_apply, d.commute_of_mem_lieCenter hZ Y, ← GGPData.bilin_apply]
    exact d.bilin_lieCentralizer_lieZero_lieCenter hY hZ
  have hnd𝔥 := restrictForm_lieCentralizer_nondegenerate d y hyss
  have hnd𝔪 : (restrictForm (lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient))
      d.bilin).Nondegenerate := by
    rw [← h𝔪]; exact d.restrictForm_lieCentralizer_lieZero_nondegenerate X.2 hXss
  have hG𝔪 : ∀ g ∈ (grpCentralizer d.G (y : d.ambientˣ)), ∀ Y ∈ (lieCentralizer d.lieZero ((y :
      d.ambientˣ) : d.ambient)),
      (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈ (lieCentralizer d.lieZero ((y : d.ambientˣ) :
          d.ambient)) :=
    fun g hg Y hY => conj_mem_lieCentralizer (fun g hg Y hY => d.conj_mem_lie0 ⟨g, hg⟩ hY) hg hY
  have hG𝔥 : ∀ g ∈ (grpCentralizer d.G (y : d.ambientˣ)), ∀ Y ∈ (lieCentralizer d.lie ((y :
      d.ambientˣ) : d.ambient)),
      (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈ (lieCentralizer d.lie ((y : d.ambientˣ) :
          d.ambient)) :=
    fun g hg Y hY => conj_mem_lieCentralizer d.conj_mem_lie_of_mem hg hY
  have hle : (lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient)) ≤ (lieCentralizer d.lie ((y
      : d.ambientˣ) : d.ambient)) := fun W hW => by
    have : W ∈ (lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient)).toSubmodule := by
      rw [hsum]; exact Submodule.mem_sup_right hW
    exact this
  have hnil : ∀ N ∈ (lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient)), IsNilpotent N → N ∈
      (lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient)) :=
      fun N hN hn => by
    obtain ⟨hNl, hNy⟩ := mem_lieCentralizer.mp hN
    exact mem_lieCentralizer.mpr ⟨d.mem_lie0_of_isNilpotent hNl hn, hNy⟩
  obtain ⟨E, hE⟩ := exists_nilOrbitEquiv_of_le (G := (grpCentralizer d.G (y : d.ambientˣ))) hle
    hnil
  -- orbits of `𝔤⁰_X` to orbits of `𝔤_y`
  let C := nilOrbitCongr (G := lieGrpCentralizer d.G (X : d.ambient)) hG.symm h𝔪
  let T := C.trans E
  have hT : ∀ O₁, (Subtype.val '' nilOrbitSet (T O₁) : Set d.ambient) =
      Subtype.val '' nilOrbitSet O₁ := fun O₁ => by
    show (Subtype.val '' nilOrbitSet (E (C O₁)) : Set d.ambient) = _
    rw [hE, image_val_nilOrbitSet_nilOrbitCongr]
  have hTreg : ∀ O₁, T O₁ ∈ NilReg (grpCentralizer d.G (y : d.ambientˣ)) (lieCentralizer d.lie ((y
      : d.ambientˣ) : d.ambient)) ↔
      O₁ ∈ NilReg _ _ := fun O₁ => by
    show E (C O₁) ∈ _ ↔ _
    rw [nilOrbitEquiv_mem_nilReg_iff hsum hdisj hcen hG𝔪 hG𝔥 E hE,
      nilOrbitCongr_mem_nilReg_iff]
  have hOT : O = T O' := eq_of_image_val_nilOrbitSet_eq (by rw [hOO', hT])
  -- the transported coefficients
  set good : NilOrbit (lieGrpCentralizer d.G (X : d.ambient)) (lieCentralizer d.lieZero (X :
      d.ambient)) → Prop :=
    fun O₁ => (∃ μ, IsOrbitMeasure (lieGrpCentralizer d.G (X : d.ambient)) (lieCentralizer
        d.lieZero (X : d.ambient))
      d.bilin ψ O₁ μ) ∧
      ∃ j, IsJHat (lieGrpCentralizer d.G (X : d.ambient)) (lieCentralizer d.lieZero (X :
          d.ambient)) d.bilin ψ
        O₁ j
  set c : NilOrbit (grpCentralizer d.G (y : d.ambientˣ)) (lieCentralizer d.lie ((y : d.ambientˣ) :
      d.ambient)) → ℂ :=
    fun O₁ => if good (T.symm O₁) then c' (T.symm O₁) else 0
  have hcT : ∀ O₁, c (T O₁) = if good O₁ then c' O₁ else 0 := fun O₁ => by
    simp [c, Equiv.symm_apply_apply]
  have hcfin : (Function.support c).Finite := by
    refine (hc'.1.image T).subset fun O₁ hO₁ => ?_
    refine ⟨T.symm O₁, ?_, T.apply_symm_apply O₁⟩
    by_contra h0
    apply hO₁
    simp [c, Function.notMem_support.mp h0]
  -- the expansions match
  have hmatch : ∀ Y ∈ (lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient)), IsRegularSS
      (lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient)) Y →
      ∑ᶠ O₁, c O₁ * jHat (grpCentralizer d.G (y : d.ambientˣ)) (lieCentralizer d.lie ((y :
          d.ambientˣ) : d.ambient)) d.bilin ψ
          O₁ Y =
        ∑ᶠ O₁, c' O₁ * jHat (lieGrpCentralizer d.G (X : d.ambient)) (lieCentralizer d.lieZero (X :
            d.ambient)) d.bilin ψ
          O₁ (Y - d.cenAlg (d.cenCoord Y)) := by
    intro Y hY hYr
    set Z := d.cenAlg (d.cenCoord Y)
    have hZ : Z ∈ d.lieCenter := d.cenAlg_mem_lieCenter _
    have hY₀ : Y - Z ∈ (lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient)) := by
      obtain ⟨hYl, hYy⟩ := mem_lieCentralizer.mp hY
      refine mem_lieCentralizer.mpr ⟨d.sub_cenAlg_cenCoord_mem_lie0 hYl, ?_⟩
      rw [mul_sub, sub_mul, hYy, d.commute_of_mem_lieCenter hZ ((y : d.ambientˣ) : d.ambient)]
    have hYZ : Z + (Y - Z) = Y := add_sub_cancel Z Y
    have hY₀r : IsRegularSS (lieCentralizer d.lieZero (X : d.ambient)) (Y - Z) := by
      rw [h𝔪]
      exact isRegularSS_of_central_add hle (hcen Z hZ) (d.isSS_of_mem_lieCenter (neg_mem hZ))
        (hYZ.symm ▸ hYr)
    rw [← finsum_comp_equiv T]
    refine finsum_congr fun O₁ => ?_
    rw [hcT]
    by_cases hg : good O₁
    · simp only [hg, ↓reduceIte]
      congr 1
      rw [← hYZ]
      have hC : (Subtype.val '' nilOrbitSet (E (C O₁)) : Set d.ambient) =
          Subtype.val '' nilOrbitSet (C O₁) := hE _
      have hg' := (exists_isOrbitMeasure_nilOrbitCongr_iff hG.symm h𝔪 d.bilin ψ O₁).mpr hg
      rw [show T O₁ = E (C O₁) from rfl,
        jHat_eq_of_central ψ hsum hdisj hcen (fun Z hZ => d.isSS_of_mem_lieCenter hZ) horth hnd𝔥
          hnd𝔪 hG𝔪 (fun O₂ μ ν hμ hν => isOrbitMeasure_unique d ψ y hyss O₂ μ ν hμ hν)
          (isOpen_setOf_isRegularSS_lieCentralizer d y hyss) hC hg'.1 hg'.2 hZ hY₀ (hYZ.symm ▸ hYr),
        hYZ]
      exact jHat_nilOrbitCongr hG.symm h𝔪 d.bilin ψ O₁ _
    · simp only [hg, ↓reduceIte]
      rw [zero_mul, jHat_eq_zero_of_not_exists ψ
        (d.restrictForm_lieCentralizer_lieZero_nondegenerate X.2 hXss)
        (d.isOpen_setOf_isRegularSS_lieCentralizer_lieZero X.2 hXss) hg (h𝔪 ▸ hY₀) hY₀r,
        mul_zero]
  have hcexp := hexp ω hω θ θ' hθχ hθθ' X hXω hXss u X₁ hX₁.1.1 hXu c' hc' y hy c hcfin hmatch
  -- the germs
  subst hOT
  by_cases hreg : O' ∈ NilReg (lieGrpCentralizer d.G (X : d.ambient))
      (lieCentralizer d.lieZero (X : d.ambient))
  · have hgood := d.exists_isOrbitMeasure_isJHat_of_mem_nilReg ψ hW hV X.2 hXss hc' hreg
    rw [germ_eq_of_hasGermExpansion d ψ hyss hcexp ((hTreg O').mpr hreg), hcT]
    simp only [show good O' from hgood, ↓reduceIte]
    have hex : ∃ c, HasGermExpansionLie d.G d.lieZero d.bilin ψ θ' (X : d.ambient) c := ⟨c', hc'⟩
    simp only [germLie0, germLie, hreg, hex, ↓reduceIte, ↓reduceDIte]
    exact (d.germLie0_unique ψ hW hV θ' X.2 hXss _ _ hex.choose_spec hc' O' hreg).symm
  · rw [germ_of_not_mem fun h => hreg ((hTreg O').mp h)]
    simp [germLie0, germLie, hreg]

/-- **Group germ at `e^X` = Lie germ at `X`**, with `θ` `χ`-equivariant under `A_G(F)` everywhere
(`exists_nhds_germ_eq_germLie0_of_regular` only uses it at points `e^{X'}`, `X' ∈ ω` regular). -/
theorem exists_nhds_germ_eq_germLie0 (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero), IsOpen ω → d.IsConjSmall ω₀ ω →
      ∀ (θ : ↥d.G → ℂ) (θ' : ↥d.lieZero → ℂ),
        (∀ (a : ↥d.AG) (g : ↥d.G), θ ((a : ↥d.G) * g) = (((χ.toHom a)⁻¹ : Circle) : ℂ) * θ g) →
        (∀ X ∈ ω, IsRegularSS d.lieZero (X : d.ambient) → ∀ g : ↥d.G,
          ((g : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieZero) : d.ambient) → θ g = θ' X) →
        ∀ X ∈ ω, IsSS F ((X : ↥d.lieZero) : d.ambient) →
          (∃ c, HasGermExpansionLie d.G d.lieZero d.bilin ψ θ' (X : d.ambient) c) →
          ∀ y : ↥d.G, ((y : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieZero) : d.ambient) →
          ∀ (O : NilOrbit (grpCentralizer d.G (y : d.ambientˣ))
                (lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient)))
            (O' : NilOrbit (lieGrpCentralizer d.G (X : d.ambient))
                (lieCentralizer d.lieZero (X : d.ambient))),
            (Subtype.val '' nilOrbitSet O : Set d.ambient) = Subtype.val '' nilOrbitSet O' →
            germ d.G d.lie d.bilin ψ θ y O = d.germLie0 ψ θ' (X : d.ambient) O' := by
  obtain ⟨ω₀, hω₀, h⟩ := d.exists_nhds_germ_eq_germLie0_of_regular ψ hW hV χ
  exact ⟨ω₀, hω₀, fun ω hω hs θ θ' hθχ hθθ' =>
    h ω hω hs θ θ' (fun _ _ _ a g _ => hθχ a g) hθθ'⟩

end GGPData

end GSpinGGP
