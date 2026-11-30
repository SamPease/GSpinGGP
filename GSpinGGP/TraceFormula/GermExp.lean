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
* `χ = 1` on `e^{𝔷}` near `0`;
* `hasGermExpansion_of_lie`: the local expansion of `θ'` at `X` gives one of `θ` at `y`;
* `germ_eq_germLie0`: the germs agree.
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
    simp [IsIdempotentElem, Prod.ext_iff]
  have h2 : IsIdempotentElem (((0 : CliffordAlgebra d.QW), (1 : CliffordAlgebra d.QV)) :
      d.ambient) := by
    simp [IsIdempotentElem, Prod.ext_iff]
  have hs : ∀ (c : F) (e : d.ambient), IsSS F e → IsSS F (algebraMap F d.ambient c * e) := by
    intro c e he
    unfold IsSS at he ⊢
    have hL : LinearMap.mulLeft F (algebraMap F d.ambient c * e) = c • LinearMap.mulLeft F e :=
      LinearMap.ext fun v => by simp [Algebra.smul_def, mul_assoc]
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

/-- **`χ = 1` on `e^{𝔷}` near `0`**: for `w` near `0`, every `a ∈ A_G(F)` with value `e^{cenAlg w}`
has `χ(a) = 1` (`ker χ` is open in `A_G(F)`, whose topology is induced from `(C(W) × C(V))^×`,
i.e. by `a ↦ (a, a⁻¹)`, and `a⁻¹ = e^{−cenAlg w}` is near `1` together with `a`). -/
theorem eventually_centralChar_expA_cenAlg (χ : CentralCharOn d) :
    ∀ᶠ w in 𝓝 (0 : F × F), ∀ a : ↥d.AG,
      (((a : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (d.cenAlg w) → χ.toHom a = 1 := by
  letI := isTopologicalRing_of_moduleTopology F d.ambient
  -- `ker χ` comes from an open set of units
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
  -- `w ↦ (e^{cenAlg w}, op e^{−cenAlg w})` tends to `(1, op 1)`
  have hc : Tendsto (fun w : F × F => (expA F (d.cenAlg w), MulOpposite.op (expA F (-d.cenAlg w))))
      (𝓝 0) (𝓝 (Units.embedProduct d.ambient 1)) := by
    have he := continuousAt_expA_at_zero F (A := d.ambient)
    have hz : Tendsto (fun w : F × F => d.cenAlg w) (𝓝 0) (𝓝 0) := by
      have := d.continuous_cenAlg.tendsto (0 : F × F)
      rwa [map_zero] at this
    have hzn : Tendsto (fun w : F × F => -d.cenAlg w) (𝓝 0) (𝓝 0) := by
      have := hz.neg
      rwa [neg_zero] at this
    have h1 := he.tendsto.comp hz
    have h2 := he.tendsto.comp hzn
    rw [expA_zero_eq_one] at h2
    rw [expA_zero_eq_one] at h1
    simp only [Units.embedProduct_apply, Units.val_one, inv_one, MulOpposite.op_one]
    exact h1.prodMk_nhds (MulOpposite.continuous_op.tendsto 1 |>.comp h2)
  obtain ⟨U, hU, hinv⟩ := expA_mul_expA_neg F (A := d.ambient)
  have hz : Tendsto (fun w : F × F => d.cenAlg w) (𝓝 0) (𝓝 0) := by
    have := d.continuous_cenAlg.tendsto (0 : F × F)
    rwa [map_zero] at this
  filter_upwards [hc hT, hz hU] with w hwT hwU a ha
  have hai : (((a : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) = expA F (-d.cenAlg w) := by
    have h := hinv _ hwU
    rw [← ha] at h
    exact (Units.inv_eq_of_mul_eq_one_right h)
  have hmem : ((a : ↥d.G) : d.ambientˣ) ∈ V := by
    apply hTV
    simp only [Set.mem_preimage, Units.embedProduct_apply]
    rw [ha, hai]
    exact hwT
  have : a ∈ (fun a : ↥d.AG => ((a : ↥d.G) : d.ambientˣ)) ⁻¹' V := hmem
  rw [hV] at this
  exact this

variable (ψ : NontrivialAddChar F)

/-- **Transport of local expansions from `X ∈ 𝔤⁰` to `y = e^X ∈ G`** (Thesis §12.4; BP §4.1).
There is a neighbourhood `ω₀` of `0` such that: let `θ` on `G(F)` be `χ`-equivariant under
`A_G(F)`, `θ'` on `𝔤⁰(F)` with `θ(g) = θ'(X')` whenever `X' ∈ ω` is regular and `g = e^{X'}`
(`ω ⊆ 𝔤⁰(F)` open), `X ∈ ω` semisimple and conjugate to an element of `ω₀`, `c'` a local
expansion of `θ'` at `X`, and `y = e^X`.  Then any `c` on `Nil(𝔤_y)` with finite support whose
expansion agrees with that of `c'` under `Y ↦ Y₀ = Y − z(Y)` (`z(Y)` the `𝔷`-component) is a local
expansion of `θ` at `y`.

For `Y ∈ 𝔤_y` small and regular, `Y = z + Y₀` with `z ∈ 𝔷`, `Y₀ ∈ 𝔤⁰_X` regular in `𝔤⁰_X`;
`y e^Y = e^z e^{X + Y₀}` with `e^z ∈ A_G(F)` and `χ(e^z) = 1`, and `X + Y₀ ∈ ω` is regular in
`𝔤⁰`, so `θ(y e^Y) = θ'(X + Y₀) = Σ c'_{O'} ĵ(O', Y₀)`. -/
theorem exists_nhds_hasGermExpansion_of_lie (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero), IsOpen ω →
      ∀ (θ : ↥d.G → ℂ) (θ' : ↥d.lieZero → ℂ),
        (∀ (a : ↥d.AG) (g : ↥d.G), θ ((a : ↥d.G) * g) = (((χ.toHom a)⁻¹ : Circle) : ℂ) * θ g) →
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
  refine ⟨Uc ∩ Ua, inter_mem hUc hUa, fun ω hω θ θ' hθχ hθθ' X hXω hXss u X₁ hX₁ hXu c' hc' y hy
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
  have hN : N ∈ 𝓝 (0 : d.ambient) := inter_mem (inter_mem (inter_mem (inter_mem hN1 hUr) hN3) hω') hUa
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
    have hcz : Commute (expA F Z) (expA F Xa) := commute_expA_of_commute (F := F) (hZc _).symm |>.symm
    rw [hy']
    show ya * _ = _
    rw [hy, hexpY, ha, hexpXY, ← mul_assoc, ← mul_assoc, hcz.eq]
  set g' : ↥d.G := a⁻¹ * y'
  have hg' : ((g' : d.ambientˣ) : d.ambient) = expA F (Xa + Y₀) := by
    have : ((g' : d.ambientˣ) : d.ambient) =
        ((((a : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) * ((y' : d.ambientˣ) : d.ambient) :=
      rfl
    rw [this, hval, ← mul_assoc, Units.inv_mul, one_mul]
  have hyg : y' = ((⟨a, haAG⟩ : ↥d.AG) : ↥d.G) * g' := by
    simp [g']
  rw [hyg, hθχ, hχa _ ha, inv_one, Circle.coe_one, one_mul,
    hθθ' ⟨Xa + Y₀, hXY0⟩ (hNω hXY0) hXY0reg g' hg',
    hexp' Y₀ hNω' hY0m hY0reg ⟨Xa + Y₀, hXY0⟩ rfl]
  exact (hmatch Y hY hYreg).symm

end GGPData

end GSpinGGP
