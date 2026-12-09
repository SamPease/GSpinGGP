/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.SOLieGeomLimit
import GSpinGGP.TraceFormula.LuoTorusHyps
import GSpinGGP.TraceFormula.LuoJHatExists

/-!
# The limit `s → 0⁺` of Luo's `m^Lie_{geom,s}` is Waldspurger's `I(θ_W, θ_V)`

* `LuoDatum.exists_eq_pair_of_isNat`, `mem_lie_and_isSS_of_isNat`: a point of `𝔱_♮(F)`, for a
  torus of Luo's `𝒯`, is `(Y, Y ⊕ 0)` with `Y` semisimple, hence semisimple in `𝔤(F)`;
* `LuoDatum.gammaIntegrand_eq_zero_of_not_cond4`: on a torus of Luo's `𝒯` whose elements violate
  Waldspurger's condition (4) (2010 §7.3, p. 1213), Luo's integrand vanishes;
* `LuoDatum.isNatW_conj_iff`, `deltaW_conj`, `weylDiscLie_diagLie_conj`, `cTheta_diagLie_conj`:
  `Y ↦ gYg⁻¹` (`g ∈ SO(W)`) preserves `𝔱_♮`, `Δ`, `D^Ḡ` and Luo's `c_θ` on the diagonal;
* `LuoDatum.isExpCompatTW_map_lieTorusConjCLE`, `integral_gammaIntegrand_conj`: it carries
  `ν(T) dY` to `ν(gTg⁻¹) dY`, so Luo's torus integrals on `(gTg⁻¹, gTg⁻¹ ⊕ 1)` and `(T, T ⊕ 1)`
  agree;
* `LuoDatum.exists_isExpCompatTW`, `exists_isExpCompatT`: the measures `ν(T) dY`, `ν(T) dX` exist
  on every torus of Waldspurger's resp. Luo's `𝒯` (through the general spin datum `L.toGGP`);
* `LuoDatum.tendsto_mGeomLieS_pureTensorLie`: **`m^Lie_{geom,s}(θ_W ⊗ θ_V) → I(θ_W, θ_V)` as
  `s → 0⁺`** (Luo §7.1; Waldspurger 2010 §7.9, p. 1219), neither `W` nor `V` a hyperbolic plane.
-/

noncomputable section

open Module MeasureTheory Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

/-! ## Tori of Luo's `𝒯` outside Waldspurger's `𝒯` -/

section Vanish

variable (ψ : NontrivialAddChar F)

/-- A point `X` of `𝔱_♮(F)`, for the torus `H''_{X₀}` of Luo's `𝒯`, is `(Y, Y ⊕ 0)` with
`Y ∈ 𝔱_{W,♮}(F)` for `T_{X₀}`, and `Y` is semisimple (`isSS_of_mem_lieTorusW_torusH`). -/
theorem exists_eq_pair_of_isNat {X₀ : Module.End F L.W} (hX₀ : L.IsGammaElt X₀) {X : L.Amb}
    (hN : L.IsNat (L.torusOf X₀) X) :
    ∃ Y : L.EndW, X = L.pair (L.asW Y) (L.extLie (L.asW Y)) ∧
      L.IsNatW (L.torusH (L.ofW X₀)) Y ∧ IsSS F Y := by
  set Y : L.EndW := L.ofW (L.fstA X)
  have hXY : X = L.pair (L.asW Y) (L.extLie (L.asW Y)) := Prod.ext rfl hN.1.1
  have hT : L.torusOf X₀ = (L.torusH (L.ofW X₀)).map L.diagU := rfl
  have hNW : L.IsNatW (L.torusH (L.ofW X₀)) Y := by
    rw [← L.isNat_diagLie_iff, ← hT, ← hXY]
    exact hN
  have hcomm0 := (L.commute_torusOf_iff (L.ofW X₀)).mp hX₀.2.2.1
  exact ⟨Y, hXY, hNW, L.isSS_of_mem_lieTorusW_torusH hX₀.1 hX₀.2.1 hcomm0 hNW.1⟩

/-- A point of `𝔱_♮(F)`, for `T` in Luo's `𝒯`, is a semisimple element of `𝔤(F)`:
`X = (Y, Y ⊕ 0)` with `Y` semisimple in `so(W)` (`exists_eq_pair_of_isNat`). -/
theorem mem_lie_and_isSS_of_isNat (T : L.GammaTorus) {X : L.Amb} (hN : L.IsNat T.1 X) :
    X ∈ L.lie ∧ IsSS F X := by
  obtain ⟨_, X₀, hX₀, rfl⟩ := T
  obtain ⟨Y, rfl, hNW, hss⟩ := L.exists_eq_pair_of_isNat hX₀ hN
  exact ⟨L.pair_mem_lie ⟨Y, hNW.1.1⟩ ⟨L.extLie Y, L.extLie_mem_soV hNW.1.1⟩,
    isSS_prod hss (L.isSS_extLie hss)⟩

/-- **Luo's integrand vanishes on a torus violating condition (4)**: if `T = H''_{X₀}` and no
`X` with `H''_X = T` satisfies W1 §7.3 condition (4), then at every `X ∈ 𝔱_♮(F)`,
`X = (Y, Y ⊕ 0)` with `ker Y = ker X₀`; condition (4) depends only on `ker Y`, so it fails at `Y`
and `c_θ(X) = 0` (`cTheta_eq_zero_of_not_cond4`). -/
theorem gammaIntegrand_eq_zero_of_not_cond4 (θ : ↥L.lie → ℂ) (T : L.GammaTorus)
    (h4 : ∀ X : L.EndW, L.IsGammaElt (L.asW X) → L.torusOf (L.asW X) = T.1 → ¬ L.Cond4 X)
    (s : ℝ) (X : L.Amb) : L.gammaIntegrand ψ θ T.1 s X = 0 := by
  obtain ⟨_, X₀, hX₀, rfl⟩ := T
  unfold gammaIntegrand
  split_ifs with hN
  swap
  · rfl
  obtain ⟨Y, hXY, hNW, hss⟩ := L.exists_eq_pair_of_isNat hX₀ hN
  have hY0 : L.ofW X₀ ∈ L.soW := hX₀.1
  have hker : LinearMap.ker (L.asW Y) = LinearMap.ker (L.asW (L.ofW X₀)) :=
    hNW.2.1.trans (L.fixedW_torusH hY0)
  have h4Y : ¬ L.Cond4 Y := by
    have h := h4 (L.ofW X₀) hX₀ rfl
    unfold Cond4 V2sub at h ⊢
    rwa [hker]
  rw [hXY, L.cTheta_eq_zero_of_not_cond4 ψ θ hNW.1.1 hss
    (L.commute_torusH_of_isSS_of_isNatW hss hNW) h4Y, mul_zero, zero_mul]

end Vanish

/-! ## Conjugating a torus of Waldspurger's `𝒯` by `SO(W)` -/

section Conj

private theorem asW_inv_asW (g : L.EndWˣ) (x : L.W) :
    L.asW ((g⁻¹ : L.EndWˣ) : L.EndW) (L.asW (g : L.EndW) x) = x := by
  change L.asW ((g⁻¹ * g : L.EndWˣ) : L.EndW) x = x
  rw [inv_mul_cancel]
  rfl

private theorem asW_asW_inv (g : L.EndWˣ) (x : L.W) :
    L.asW (g : L.EndW) (L.asW ((g⁻¹ : L.EndWˣ) : L.EndW) x) = x := by
  change L.asW ((g * g⁻¹ : L.EndWˣ) : L.EndW) x = x
  rw [mul_inv_cancel]
  rfl

private theorem conj_mul_conj (a ai x y : L.EndW) (h : ai * a = 1) :
    a * x * ai * (a * y * ai) = a * (x * y) * ai := by
  calc a * x * ai * (a * y * ai) = a * x * (ai * a) * y * ai := by simp only [mul_assoc]
    _ = a * (x * y) * ai := by rw [h]; simp only [mul_one, mul_assoc]

private theorem mem_fixedW_iff {T : Subgroup L.EndWˣ} {w : L.W} :
    w ∈ L.fixedW T ↔ ∀ t ∈ T, L.asW ((t : L.EndWˣ) : L.EndW) w = w := by
  constructor
  · intro h t ht
    have := (Submodule.mem_iInf _).mp h ⟨t, ht⟩
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at this
  · intro h
    refine (Submodule.mem_iInf _).mpr fun t => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
    exact h t t.2

/-- `W''_{gTg⁻¹} = g W''_T`. -/
theorem mem_fixedW_map_conj {T : Subgroup L.EndWˣ} (g : L.EndWˣ) {w : L.W} :
    w ∈ L.fixedW (T.map (MulAut.conj g).toMonoidHom) ↔
      L.asW ((g⁻¹ : L.EndWˣ) : L.EndW) w ∈ L.fixedW T := by
  rw [mem_fixedW_iff, mem_fixedW_iff]
  constructor
  · intro h t ht
    have h1 : L.asW (g : L.EndW) (L.asW ((t : L.EndWˣ) : L.EndW)
        (L.asW ((g⁻¹ : L.EndWˣ) : L.EndW) w)) = w := h _ ⟨t, ht, rfl⟩
    have h2 := congrArg (L.asW ((g⁻¹ : L.EndWˣ) : L.EndW)) h1
    rwa [asW_inv_asW] at h2
  · rintro h _ ⟨t, ht, rfl⟩
    change L.asW (g : L.EndW) (L.asW ((t : L.EndWˣ) : L.EndW)
        (L.asW ((g⁻¹ : L.EndWˣ) : L.EndW) w)) = w
    rw [h t ht, asW_asW_inv]

/-- **`Y ↦ gYg⁻¹` maps `𝔱_W(T)` into `𝔱_W(gTg⁻¹)`** for `g ∈ SO(W)`. -/
theorem conj_mem_lieTorusW {T : Subgroup L.EndWˣ} {g : L.EndWˣ} (hg : g ∈ L.SOW) {Y : L.EndW}
    (hY : Y ∈ L.lieTorusW T) :
    (g : L.EndW) * Y * ((g⁻¹ : L.EndWˣ) : L.EndW) ∈
      L.lieTorusW (T.map (MulAut.conj g).toMonoidHom) := by
  have hgi : ((g⁻¹ : L.EndWˣ) : L.EndW) * (g : L.EndW) = 1 := Units.inv_mul g
  refine ⟨L.conj_mem_soW g hg Y hY.1, ?_, fun w hw => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    change (g : L.EndW) * (t : L.EndW) * ((g⁻¹ : L.EndWˣ) : L.EndW) *
        ((g : L.EndW) * Y * ((g⁻¹ : L.EndWˣ) : L.EndW)) =
      (g : L.EndW) * Y * ((g⁻¹ : L.EndWˣ) : L.EndW) *
        ((g : L.EndW) * (t : L.EndW) * ((g⁻¹ : L.EndWˣ) : L.EndW))
    rw [conj_mul_conj _ _ _ _ _ hgi, conj_mul_conj _ _ _ _ _ hgi, hY.2.1 t ht]
  · change L.asW (g : L.EndW) (L.asW Y (L.asW ((g⁻¹ : L.EndWˣ) : L.EndW) w)) = 0
    rw [hY.2.2 _ ((L.mem_fixedW_map_conj g).mp hw), map_zero]

/-- `gYg⁻¹` as an endomorphism of `W` is `e ∘ Y ∘ e⁻¹`, `e = g`. -/
theorem asW_conj (g : L.EndWˣ) (Y : L.EndW) :
    L.asW ((g : L.EndW) * Y * ((g⁻¹ : L.EndWˣ) : L.EndW)) =
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv F L.W g : L.W ≃ₗ[F] L.W) : L.W →ₗ[F] L.W)
        ∘ₗ L.asW Y ∘ₗ
        ((LinearMap.GeneralLinearGroup.generalLinearEquiv F L.W g).symm : L.W →ₗ[F] L.W) :=
  LinearMap.ext fun _ => rfl

private theorem charpoly_restrict_range_conj {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (f : V →ₗ[F] V) (e : V ≃ₗ[F] V) :
    LinearMap.charpoly (((e : V →ₗ[F] V) ∘ₗ f ∘ₗ (e.symm : V →ₗ[F] V)).restrict
      (p := LinearMap.range ((e : V →ₗ[F] V) ∘ₗ f ∘ₗ (e.symm : V →ₗ[F] V)))
      (q := LinearMap.range ((e : V →ₗ[F] V) ∘ₗ f ∘ₗ (e.symm : V →ₗ[F] V)))
      (fun v _ => LinearMap.mem_range_self _ v)) =
    LinearMap.charpoly (f.restrict (p := LinearMap.range f) (q := LinearMap.range f)
      (fun v _ => LinearMap.mem_range_self _ v)) := by
  let φ := e.ofSubmodules _ _ (range_conj_eq_map f e)
  rw [← LinearEquiv.charpoly_conj φ]
  congr 1

private theorem charpoly_restrict_range_of_eq {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {f f' : V →ₗ[F] V} (h : f = f') :
    LinearMap.charpoly (f.restrict (p := LinearMap.range f) (q := LinearMap.range f)
      (fun v _ => LinearMap.mem_range_self _ v)) =
    LinearMap.charpoly (f'.restrict (p := LinearMap.range f') (q := LinearMap.range f')
      (fun v _ => LinearMap.mem_range_self _ v)) := by
  subst h
  rfl

/-- **`Δ(gYg⁻¹) = Δ(Y)`.** -/
theorem deltaW_conj (g : L.EndWˣ) (Y : L.EndW) :
    L.deltaW ((g : L.EndW) * Y * ((g⁻¹ : L.EndWˣ) : L.EndW)) = L.deltaW Y := by
  change absF (detIm (L.asW ((g : L.EndW) * Y * ((g⁻¹ : L.EndWˣ) : L.EndW)))) =
    absF (detIm (L.asW Y))
  rw [congrArg detIm (L.asW_conj g Y), detIm_conj]

/-- **`Y ↦ gYg⁻¹` maps `𝔱_{W,♮}(T)` into `𝔱_{W,♮}(gTg⁻¹)`** for `g ∈ SO(W)`. -/
theorem isNatW_conj {T : Subgroup L.EndWˣ} {g : L.EndWˣ} (hg : g ∈ L.SOW) {Y : L.EndW}
    (hY : L.IsNatW T Y) :
    L.IsNatW (T.map (MulAut.conj g).toMonoidHom)
      ((g : L.EndW) * Y * ((g⁻¹ : L.EndWˣ) : L.EndW)) := by
  refine ⟨L.conj_mem_lieTorusW hg hY.1, ?_, ?_⟩
  · ext w
    rw [LinearMap.mem_ker, L.mem_fixedW_map_conj g, ← hY.2.1, LinearMap.mem_ker]
    change L.asW (g : L.EndW) (L.asW Y (L.asW ((g⁻¹ : L.EndWˣ) : L.EndW) w)) = 0 ↔ _
    constructor
    · intro h
      have h2 := congrArg (L.asW ((g⁻¹ : L.EndWˣ) : L.EndW)) h
      rwa [asW_inv_asW, map_zero] at h2
    · intro h
      rw [h, map_zero]
  · rw [charpoly_restrict_range_of_eq (L.asW_conj g Y), charpoly_restrict_range_conj]
    exact hY.2.2

theorem isNatW_conj_iff {T : Subgroup L.EndWˣ} {g : L.EndWˣ} (hg : g ∈ L.SOW) (Y : L.EndW) :
    L.IsNatW (T.map (MulAut.conj g).toMonoidHom) ((g : L.EndW) * Y * ((g⁻¹ : L.EndWˣ) : L.EndW)) ↔
      L.IsNatW T Y := by
  refine ⟨fun h => ?_, L.isNatW_conj hg⟩
  have h' := L.isNatW_conj (inv_mem hg) h
  rw [Subgroup.map_conj_inv_map_conj] at h'
  have e : ((g⁻¹ : L.EndWˣ) : L.EndW) * ((g : L.EndW) * Y * ((g⁻¹ : L.EndWˣ) : L.EndW)) *
      ((g⁻¹⁻¹ : L.EndWˣ) : L.EndW) = Y := by
    rw [inv_inv]
    simp [mul_assoc]
  rwa [e] at h'

/-- `(gYg⁻¹, gYg⁻¹ ⊕ 0) = (g, g ⊕ 1) (Y, Y ⊕ 0) (g, g ⊕ 1)⁻¹`. -/
theorem diagLie_conj (g : L.EndWˣ) (Y : L.EndW) :
    L.pair (L.asW ((g : L.EndW) * Y * ((g⁻¹ : L.EndWˣ) : L.EndW)))
        (L.extLie (L.asW ((g : L.EndW) * Y * ((g⁻¹ : L.EndWˣ) : L.EndW)))) =
      unitConj F (L.diagU g) (L.pair (L.asW Y) (L.extLie (L.asW Y))) := by
  refine Prod.ext rfl (LinearMap.ext fun v => ?_)
  rfl

/-- **`D^Ḡ` is invariant under `SO(W)`** on the diagonal. -/
theorem weylDiscLie_diagLie_conj {g : L.EndWˣ} (hg : g ∈ L.SOW) {Y : L.EndW} (hY : Y ∈ L.soW) :
    weylDiscLie L.lie (L.pair (L.asW ((g : L.EndW) * Y * ((g⁻¹ : L.EndWˣ) : L.EndW)))
        (L.extLie (L.asW ((g : L.EndW) * Y * ((g⁻¹ : L.EndWˣ) : L.EndW))))) =
      weylDiscLie L.lie (L.pair (L.asW Y) (L.extLie (L.asW Y))) := by
  have hu := L.diagU_mem_Gbar hg
  rw [L.diagLie_conj g Y, unitConj_apply]
  refine weylDiscLie_units_conj L.lie _ (le_antisymm ?_ fun X hX => ?_)
    ⟨hY, L.extLie_mem_soV hY⟩
  · rintro _ ⟨X, hX, rfl⟩
    exact L.conj_mem_lie_of_mem_Gbar _ hu X hX
  · have := L.conj_mem_lie_of_mem_Gbar _ (inv_mem hu) X hX
    simp only [inv_inv] at this
    exact ⟨_, this, by simp [conjAd, mul_assoc]⟩

variable (ψ : NontrivialAddChar F)

/-- **Luo's `c_θ` is invariant under `SO(W)`** on the diagonal: for semisimple `Y ∈ so(W)` with
commutative `T_Y` and `g ∈ SO(W)`, `c_θ(gYg⁻¹, gYg⁻¹ ⊕ 0) = c_θ(Y, Y ⊕ 0)`
(`cTheta_unitConj_diagU` for `p = g⁻¹`, with its hypotheses at `(Y, Y ⊕ 0)`:
`isOpen_setOf_isRegularSS_lieCentralizer_lie`, `isOrbitMeasure_unique_lieCentralizer`,
`orbitChoice_unique`). -/
theorem cTheta_diagLie_conj {θ : ↥L.lie → ℂ}
    (hθ : IsLieQuasiCharacter L.Gbar L.lie L.traceForm ψ θ) {g : L.EndWˣ} (hg : g ∈ L.SOW)
    {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y)
    (hcomm : ∀ a ∈ L.torusH Y, ∀ b ∈ L.torusH Y, Commute a b) :
    L.cTheta ψ θ (L.pair (L.asW ((g : L.EndW) * Y * ((g⁻¹ : L.EndWˣ) : L.EndW)))
        (L.extLie (L.asW ((g : L.EndW) * Y * ((g⁻¹ : L.EndWˣ) : L.EndW))))) =
      L.cTheta ψ θ (L.pair (L.asW Y) (L.extLie (L.asW Y))) := by
  set M₀ := L.pair (L.asW Y) (L.extLie (L.asW Y)) with hM₀
  have hM₀l : M₀ ∈ L.lie := ⟨hY, L.extLie_mem_soV hY⟩
  have hssM₀ : IsSS F M₀ := isSS_prod hss (L.isSS_extLie hss)
  rw [L.diagLie_conj g Y]
  have hu := L.diagU_mem_Gbar hg
  have hM : unitConj F (L.diagU g) M₀ ∈ L.lie := L.conj_mem_lie_of_mem_Gbar _ hu M₀ hM₀l
  have hssM : IsSS F (unitConj F (L.diagU g) M₀) := (isSS_units_conj _ M₀).mpr hssM₀
  have e : unitConj F (L.diagU g⁻¹) (unitConj F (L.diagU g) M₀) = M₀ := by
    have hinv : L.diagU g⁻¹ = (L.diagU g)⁻¹ := map_inv L.diagU (g : (Module.End F L.W)ˣ)
    rw [hinv, unitConj_apply, unitConj_apply]
    simp [mul_assoc]
  have hopen : IsOpen {Z : ↥(lieCentralizer L.lie M₀) |
      IsRegularSS (lieCentralizer L.lie M₀) (Z : L.Amb)} :=
    L.isOpen_setOf_isRegularSS_lieCentralizer_lie
      (L.isOpen_setOf_isRegularSS_lieCentralizer_soW hY hss)
      (L.isOpen_setOf_isRegularSS_lieCentralizer_soV (L.extLie_mem_soV hY) (L.isSS_extLie hss))
  have key := L.cTheta_unitConj_diagU L.isNondeg_QV ψ hθ (inv_mem hg) hM hssM
    (by rw [e]; exact hopen)
    (by
      rw [e]
      exact fun _ _ _ h1 h2 => isOrbitMeasure_unique_lieCentralizer L.conj_mem_lie_of_mem_Gbar
        L.eventually_exists_Gbar_eq_expA L.eventually_mem_lie_of_expA_mem M₀ h1 h2)
    (by rw [e]; exact L.orbitChoice_unique hY hss hcomm)
  rw [e] at key
  exact key.symm

end Conj

/-! ## The measures under conjugation, and the torus integrals -/

section ConjMeasure

/-- `t ↦ gtg⁻¹`, `T ≃ gTg⁻¹`, as topological groups. -/
def torusConjEquiv (T : Subgroup L.EndWˣ) (g : L.EndWˣ) :
    ↥T ≃ₜ* ↥(T.map (MulAut.conj g).toMonoidHom) :=
  { Subgroup.equivMapOfInjective T (MulAut.conj g).toMonoidHom (MulAut.conj g).injective with
    continuous_toFun :=
      (show Continuous fun t : ↥T => g * (t : L.EndWˣ) * g⁻¹ from
        (continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _
    continuous_invFun := by
      refine Continuous.subtype_mk ((show Continuous fun t : ↥(T.map (MulAut.conj g).toMonoidHom) =>
        g⁻¹ * (t : L.EndWˣ) * g from
          (continuous_const.mul continuous_subtypeVal).mul continuous_const).congr fun t => ?_) _
      obtain ⟨_, s, hs, rfl⟩ := t
      have h := congrArg Subtype.val ((Subgroup.equivMapOfInjective T
        (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).symm_apply_apply ⟨s, hs⟩)
      refine Eq.trans ?_ h.symm
      change g⁻¹ * (g * s * g⁻¹) * g = s
      group }

/-- `Y ↦ gYg⁻¹`, `𝔱_W(T) ≃ 𝔱_W(gTg⁻¹)`, for `g ∈ SO(W)`. -/
def lieTorusConjEquiv (T : Subgroup L.EndWˣ) {g : L.EndWˣ} (hg : g ∈ L.SOW) :
    ↥(L.lieTorusW T) ≃ₗ[F] ↥(L.lieTorusW (T.map (MulAut.conj g).toMonoidHom)) where
  toFun Y := ⟨(g : L.EndW) * Y.1 * ((g⁻¹ : L.EndWˣ) : L.EndW), L.conj_mem_lieTorusW hg Y.2⟩
  invFun Y := ⟨((g⁻¹ : L.EndWˣ) : L.EndW) * Y.1 * (g : L.EndW), by
    have h := L.conj_mem_lieTorusW (inv_mem hg) Y.2
    rwa [Subgroup.map_conj_inv_map_conj, inv_inv] at h⟩
  map_add' Y Z := Subtype.ext (show (g : L.EndW) * (Y.1 + Z.1) * ((g⁻¹ : L.EndWˣ) : L.EndW) =
      (g : L.EndW) * Y.1 * ((g⁻¹ : L.EndWˣ) : L.EndW) +
        (g : L.EndW) * Z.1 * ((g⁻¹ : L.EndWˣ) : L.EndW) by rw [mul_add, add_mul])
  map_smul' c Y := Subtype.ext (show (g : L.EndW) * (c • Y.1) * ((g⁻¹ : L.EndWˣ) : L.EndW) =
      c • ((g : L.EndW) * Y.1 * ((g⁻¹ : L.EndWˣ) : L.EndW)) by
    rw [mul_smul_comm, smul_mul_assoc])
  left_inv _ := Subtype.ext (by simp [mul_assoc])
  right_inv _ := Subtype.ext (by simp [mul_assoc])

/-- `Y ↦ gYg⁻¹` is a homeomorphism (finite dimension). -/
def lieTorusConjCLE (T : Subgroup L.EndWˣ) {g : L.EndWˣ} (hg : g ∈ L.SOW) :
    ↥(L.lieTorusW T) ≃L[F] ↥(L.lieTorusW (T.map (MulAut.conj g).toMonoidHom)) :=
  haveI := submodule_isModuleTopology (L.lieTorusW T)
  haveI := submodule_isModuleTopology (L.lieTorusW (T.map (MulAut.conj g).toMonoidHom))
  { L.lieTorusConjEquiv T hg with
    continuous_toFun :=
      IsModuleTopology.continuous_of_linearMap (L.lieTorusConjEquiv T hg).toLinearMap
    continuous_invFun :=
      IsModuleTopology.continuous_of_linearMap (L.lieTorusConjEquiv T hg).symm.toLinearMap }

@[simp] theorem coe_lieTorusConjCLE (T : Subgroup L.EndWˣ) {g : L.EndWˣ} (hg : g ∈ L.SOW)
    (Y : ↥(L.lieTorusW T)) :
    ((L.lieTorusConjCLE T hg Y : ↥(L.lieTorusW (T.map (MulAut.conj g).toMonoidHom))) : L.EndW) =
      (g : L.EndW) * Y.1 * ((g⁻¹ : L.EndWˣ) : L.EndW) := rfl

/-- **Conjugation carries `ν(T) dY` to `ν(gTg⁻¹) dY`**: `e^{gYg⁻¹} = g e^Y g⁻¹`
(`expA_units_conj`) and `T ≃ gTg⁻¹` (`torusConjEquiv`, `exists_nhds_map_eq_probHaar`). -/
theorem isExpCompatTW_map_lieTorusConjCLE {T : Subgroup L.EndWˣ} [CompactSpace ↥T]
    {g : L.EndWˣ} (hg : g ∈ L.SOW) {μ : Measure ↥(L.lieTorusW T)} (hμ : L.IsExpCompatTW T μ) :
    L.IsExpCompatTW (T.map (MulAut.conj g).toMonoidHom) (μ.map (L.lieTorusConjCLE T hg)) := by
  let _ : MeasurableSpace ↥T := borel _
  have _ : BorelSpace ↥T := ⟨rfl⟩
  let _ : MeasurableSpace ↥(T.map (MulAut.conj g).toMonoidHom) := borel _
  have _ : BorelSpace ↥(T.map (MulAut.conj g).toMonoidHom) := ⟨rfl⟩
  have := submodule_isTopologicalAddGroup (L.lieTorusW T)
  have := submodule_isTopologicalAddGroup (L.lieTorusW (T.map (MulAut.conj g).toMonoidHom))
  obtain ⟨hμH, U, hU, hUS⟩ := hμ
  let e := L.lieTorusConjCLE T hg
  let E := L.torusConjEquiv T g
  have : CompactSpace ↥(T.map (MulAut.conj g).toMonoidHom) := E.toHomeomorph.compactSpace
  refine ⟨e.toLinearEquiv.toAddEquiv.isAddHaarMeasure_map _ e.continuous e.symm.continuous,
    exists_nhds_map_eq_probHaar e.toHomeomorph (map_zero e) E
      (ρQ := fun t Y => ((t : L.EndWˣ) : L.EndW) = expA F (Y : L.EndW))
      (ρR := fun t Y => ((t : L.EndWˣ) : L.EndW) = expA F (Y : L.EndW)) Filter.univ_mem
      (fun t Y _ => ?_) hU hUS⟩
  change (g : L.EndW) * ((t : L.EndWˣ) : L.EndW) * ((g⁻¹ : L.EndWˣ) : L.EndW) =
      expA F ((g : L.EndW) * (Y : L.EndW) * ((g⁻¹ : L.EndWˣ) : L.EndW)) ↔ _
  rw [expA_units_conj]
  constructor
  · intro h
    have h' := congrArg (fun Z : L.EndW => ((g⁻¹ : L.EndWˣ) : L.EndW) * Z * (g : L.EndW)) h
    simpa [mul_assoc] using h'
  · intro h
    rw [h]

variable (ψ : NontrivialAddChar F)

/-- **Luo's integrand is invariant under `SO(W)`** on the diagonal: for a torus `T` of
Waldspurger's `𝒯` and `g ∈ SO(W)`, the integrand on `(gTg⁻¹, gTg⁻¹ ⊕ 1)` at
`(gYg⁻¹, gYg⁻¹ ⊕ 0)` is the integrand on `(T, T ⊕ 1)` at `(Y, Y ⊕ 0)`. -/
theorem gammaIntegrand_diagLie_conj {θ : ↥L.lie → ℂ}
    (hθ : IsLieQuasiCharacter L.Gbar L.lie L.traceForm ψ θ) (T : L.W1Torus) {g : L.EndWˣ}
    (hg : g ∈ L.SOW) (s : ℝ) (Y : L.EndW) :
    L.gammaIntegrand ψ θ ((T.1.map (MulAut.conj g).toMonoidHom).map L.diagU) s
        (L.pair (L.asW ((g : L.EndW) * Y * ((g⁻¹ : L.EndWˣ) : L.EndW)))
          (L.extLie (L.asW ((g : L.EndW) * Y * ((g⁻¹ : L.EndWˣ) : L.EndW))))) =
      L.gammaIntegrand ψ θ (T.1.map L.diagU) s (L.pair (L.asW Y) (L.extLie (L.asW Y))) := by
  unfold gammaIntegrand
  have hiff : L.IsNat ((T.1.map (MulAut.conj g).toMonoidHom).map L.diagU)
      (L.pair (L.asW ((g : L.EndW) * Y * ((g⁻¹ : L.EndWˣ) : L.EndW)))
        (L.extLie (L.asW ((g : L.EndW) * Y * ((g⁻¹ : L.EndWˣ) : L.EndW))))) ↔
      L.IsNat (T.1.map L.diagU) (L.pair (L.asW Y) (L.extLie (L.asW Y))) := by
    rw [L.isNat_diagLie_iff, L.isNat_diagLie_iff, L.isNatW_conj_iff hg]
  by_cases hN : L.IsNatW T.1 Y
  · have hN0 := (L.isNat_diagLie_iff T.1 Y).mpr hN
    have hN1 := hiff.mpr hN0
    simp only [hN0, hN1, ↓reduceIte]
    have hss : IsSS F Y := L.isSS_of_mem_lieTorusW T hN.1
    have hd : L.delta (L.pair (L.asW ((g : L.EndW) * Y * ((g⁻¹ : L.EndWˣ) : L.EndW)))
        (L.extLie (L.asW ((g : L.EndW) * Y * ((g⁻¹ : L.EndWˣ) : L.EndW))))) =
        L.delta (L.pair (L.asW Y) (L.extLie (L.asW Y))) := L.deltaW_conj g Y
    rw [L.weylDiscLie_diagLie_conj hg hN.1.1, hd,
      L.cTheta_diagLie_conj ψ hθ hg hN.1.1 hss (L.commute_torusH_of_isNatW T hN)]
  · have hN0 : ¬ L.IsNat (T.1.map L.diagU) (L.pair (L.asW Y) (L.extLie (L.asW Y))) :=
      fun h => hN ((L.isNat_diagLie_iff T.1 Y).mp h)
    simp only [hN0, mt hiff.mp hN0, ↓reduceIte]

/-- **Luo's torus integral on `(gTg⁻¹, gTg⁻¹ ⊕ 1)` is that on `(T, T ⊕ 1)`**, for a torus `T` of
Waldspurger's `𝒯`, `g ∈ SO(W)` and the measures `ν(·) dX` (any `exp`-compatible measure on
Luo's `𝔱`, and the image of `ν(T) dY` on the right). -/
theorem integral_gammaIntegrand_conj {θ : ↥L.lie → ℂ}
    (hθ : IsLieQuasiCharacter L.Gbar L.lie L.traceForm ψ θ) (T : L.W1Torus) {g : L.EndWˣ}
    (hg : g ∈ L.SOW) {μW : Measure ↥(L.lieTorusW T.1)} (hμW : L.IsExpCompatTW T.1 μW)
    {μ : Measure ↥(L.lieTorus ((T.1.map (MulAut.conj g).toMonoidHom).map L.diagU))}
    (hμ : L.IsExpCompatT ((T.1.map (MulAut.conj g).toMonoidHom).map L.diagU) μ) (s : ℝ) :
    ∫ X, L.gammaIntegrand ψ θ ((T.1.map (MulAut.conj g).toMonoidHom).map L.diagU) s X ∂μ =
      ∫ X, L.gammaIntegrand ψ θ (T.1.map L.diagU) s X ∂(μW.map (L.lieTorusDiagCLE T.1)) := by
  have := L.compactSpace_w1Torus T
  have : CompactSpace ↥(T.1.map (MulAut.conj g).toMonoidHom) :=
    (L.torusConjEquiv T.1 g).toHomeomorph.compactSpace
  have hμW₁ := L.isExpCompatTW_map_lieTorusConjCLE hg hμW
  have hμ' := L.isExpCompatT_map_lieTorusDiagCLE (T.1.map (MulAut.conj g).toMonoidHom) hμW₁
  have := submodule_isTopologicalAddGroup
    (L.lieTorus ((T.1.map (MulAut.conj g).toMonoidHom).map L.diagU))
  obtain ⟨_, _, _, _, _⟩ :=
    submodule_topology (L.lieTorus ((T.1.map (MulAut.conj g).toMonoidHom).map L.diagU))
  have hH := hμ.1
  have hH' := hμ'.1
  have he : μ = (μW.map (L.lieTorusConjCLE T.1 hg)).map
      (L.lieTorusDiagCLE (T.1.map (MulAut.conj g).toMonoidHom)) :=
    Measure.eq_of_isAddHaarMeasure_of_eq_near_zero _ hμ.2 hμ'.2
  rw [he]
  rw [show (μW.map (L.lieTorusConjCLE T.1 hg)).map
        (L.lieTorusDiagCLE (T.1.map (MulAut.conj g).toMonoidHom)) =
      (μW.map (L.lieTorusConjCLE T.1 hg)).map (L.lieTorusDiagCLE
        (T.1.map (MulAut.conj g).toMonoidHom)).toHomeomorph.toMeasurableEquiv from rfl,
    MeasureTheory.integral_map_equiv,
    show μW.map (L.lieTorusConjCLE T.1 hg) =
      μW.map (L.lieTorusConjCLE T.1 hg).toHomeomorph.toMeasurableEquiv from rfl,
    MeasureTheory.integral_map_equiv,
    show μW.map (L.lieTorusDiagCLE T.1) =
      μW.map (L.lieTorusDiagCLE T.1).toHomeomorph.toMeasurableEquiv from rfl,
    MeasureTheory.integral_map_equiv]
  exact integral_congr_ae (Eventually.of_forall fun Y =>
    L.gammaIntegrand_diagLie_conj ψ hθ T hg s Y)

end ConjMeasure

/-! ## Existence of the measures -/

section Exists

/-- **`𝔱_W(T_X)` carries `ν(T_X) dY`** for `X ∈ Γ^Lie(Ḡ, H̄)`: for the general spin datum
`L.toGGP`, whose Luo datum has the `W`-data of `L` (only `D ⊕ Z` is rebased), the torus
`(T_X, T_X ⊕ 1)` carries `ν dX` (`exists_luo_isExpCompatT`), and `(Y, Y ⊕ 0) ↦ Y` carries it to
`𝔱_W(T_X)` (`isExpCompatTW_map_lieTorusDiagCLE_symm`). -/
theorem exists_isExpCompatTW_torusH {X : L.EndW} (hX : L.IsGammaElt (L.asW X)) :
    ∃ μ, L.IsExpCompatTW (L.torusH X) μ := by
  have hG : L.toGGP.luoOf.IsGammaElt (L.asW X) := (L.toGGP_luoOf_isGammaElt_iff _).2 hX
  obtain ⟨μ, hμ⟩ := L.toGGP.exists_luo_isExpCompatT ⟨_, L.asW X, hG, rfl⟩
  have : CompactSpace ↥(L.toGGP.luoOf.torusH X) := (L.compactSpace_torusOf_iff X).mp hX.2.2.2
  exact ⟨_, L.toGGP.luoOf.isExpCompatTW_map_lieTorusDiagCLE_symm (L.toGGP.luoOf.torusH X) hμ⟩

/-- **Every torus of Waldspurger's `𝒯` carries `ν(T) dY`** (`IsExpCompatTW`;
`exists_isExpCompatTW_torusH`). -/
theorem exists_isExpCompatTW (T : L.W1Torus) : ∃ μ, L.IsExpCompatTW T.1 μ := by
  obtain ⟨_, Y, hY, rfl⟩ := T
  exact L.exists_isExpCompatTW_torusH ((L.isW1Elt_iff Y).mp hY).1

/-- **Every torus of Luo's `𝒯` carries `ν(T) dX`** (`IsExpCompatT`): the image of `ν(T_X) dY`
(`exists_isExpCompatTW_torusH`, `isExpCompatT_map_lieTorusDiagCLE`). -/
theorem exists_isExpCompatT (T : L.GammaTorus) : ∃ μ, L.IsExpCompatT T.1 μ := by
  obtain ⟨_, X, hX, rfl⟩ := T
  obtain ⟨μ, hμ⟩ := L.exists_isExpCompatTW_torusH (X := L.ofW X) hX
  have : CompactSpace ↥(L.torusH (L.ofW X)) := (L.compactSpace_torusOf_iff _).mp hX.2.2.2
  exact ⟨_, L.isExpCompatT_map_lieTorusDiagCLE (L.torusH (L.ofW X)) hμ⟩

end Exists

/-! ## The sum over the classes -/

section Sum

variable (ψ : NontrivialAddChar F)

/-- The per-class limit, for a class of Luo's `𝒯` represented by `(gTg⁻¹, gTg⁻¹ ⊕ 1)` with `T` a
torus of Waldspurger's `𝒯` and `g ∈ SO(W)`. -/
theorem tendsto_integral_gammaIntegrand_of_eq_conj (hW : ¬ IsHypPlane L.QW)
    (hV2 : ¬ IsHypPlane L.QV)
    {μH : Measure ↥L.SOW} {fW θW : ↥L.soW → ℂ} (hfW : IsTestFn fW)
    (hθW : L.IsThetaFW1W ψ μH fW θW)
    {fV : ↥L.soV → ℂ} (hfV : L.IsVeryCuspidal fV) {μG : Measure ↥L.SOV}
    (hμG : μG.IsHaarMeasure) {θV : ↥L.soV → ℂ} (hθV : L.IsThetaFW1 ψ μG fV θV)
    (T' : L.GammaTorus) (T : L.W1Torus) {g : L.EndWˣ} (hg : g ∈ L.SOW)
    (hT' : T'.1 = (T.1.map (MulAut.conj g).toMonoidHom).map L.diagU)
    {μ : Measure ↥(L.lieTorus T'.1)} (hμ : L.IsExpCompatT T'.1 μ)
    {μW : Measure ↥(L.lieTorusW T.1)} (hμW : L.IsExpCompatTW T.1 μW) :
    Tendsto (fun s : ℝ => ∫ X, L.gammaIntegrand ψ (L.pureTensorLie θW θV) T'.1 s X ∂μ)
      (𝓝[>] 0) (𝓝 (∫ Y : ↥(L.lieTorusW T.1), L.geomIntegrand ψ θW θV T.1 Y ∂μW)) := by
  obtain ⟨T'', hT''⟩ := T'
  change T'' = _ at hT'
  subst hT'
  have := L.compactSpace_w1Torus T
  have hθ := L.isLieQuasiCharacter_pureTensorLie_of_not_isHypPlane ψ hW hV2 hθW.1 hθV.1
  have e : ∀ s : ℝ, ∫ X, L.gammaIntegrand ψ (L.pureTensorLie θW θV)
      ((T.1.map (MulAut.conj g).toMonoidHom).map L.diagU) s X ∂μ =
      ∫ X, L.gammaIntegrand ψ (L.pureTensorLie θW θV) (T.1.map L.diagU) s X
        ∂(μW.map (L.lieTorusDiagCLE T.1)) := fun s =>
    L.integral_gammaIntegrand_conj ψ hθ T hg hμW hμ s
  simp only [e]
  exact L.tendsto_integral_gammaIntegrand_diagU ψ hW hV2 hfW hθW hfV hμG hθV T hμW
    (L.isExpCompatT_map_lieTorusDiagCLE T.1 hμW)

/-- **`lim_{s → 0⁺} m^Lie_{geom,s}(θ_W ⊗ θ_V) = I(θ_W, θ_V)`** (Luo §7.1 against Waldspurger
2010 §7.9, p. 1219), for `θ_W = θ_{f_W}` (`f_W` a test function on `so(W)(F)`) and
`θ_V = θ_{f_V}` (`f_V` very cuspidal on `so(V)(F)`), neither `W` nor `V` a hyperbolic plane, and
the measures `ν(T) dX` on both sides (`IsExpCompatT`, `IsExpCompatTW`).  The classes of Luo's
`𝒯` are those of Waldspurger's `𝒯` (`exists_w1Class_embedding`, with the same Weyl group orders)
and classes on which condition (4) fails, where the integrand vanishes
(`gammaIntegrand_eq_zero_of_not_cond4`); on the former the torus integrals do not depend on the
representative (`integral_gammaIntegrand_conj`) and converge to Waldspurger's
(`tendsto_integral_gammaIntegrand_diagU`).  Relative to Waldspurger 2010 §7.9 (p. 1219), which
has neither `¬ IsHypPlane` hypothesis and allows any quasi-character `θ`, both restrictions are
those of `luo_lie_geomExpansion_SO`; Luo's Prop. 7.1.2(3) (p. 43) is stated for `θ ∈ QC_c(𝔤)`, and
`θ_W = θ_{f_W}` supplies the compact support on `𝔱`.  The families `μT`, `μTW` exist
(`exists_isExpCompatT`, `exists_isExpCompatTW`). -/
theorem tendsto_mGeomLieS_pureTensorLie (hW : ¬ IsHypPlane L.QW) (hV2 : ¬ IsHypPlane L.QV)
    {μH : Measure ↥L.SOW} {fW θW : ↥L.soW → ℂ} (hfW : IsTestFn fW)
    (hθW : L.IsThetaFW1W ψ μH fW θW)
    {fV : ↥L.soV → ℂ} (hfV : L.IsVeryCuspidal fV) {μG : Measure ↥L.SOV}
    (hμG : μG.IsHaarMeasure) {θV : ↥L.soV → ℂ} (hθV : L.IsThetaFW1 ψ μG fV θV)
    (μT : ∀ T : L.GammaTorus, Measure ↥(L.lieTorus T.1))
    (hμT : ∀ T : L.GammaTorus, L.IsExpCompatT T.1 (μT T))
    (μTW : ∀ T : L.W1Torus, Measure ↥(L.lieTorusW T.1))
    (hμTW : ∀ T : L.W1Torus, L.IsExpCompatTW T.1 (μTW T)) :
    Tendsto (L.mGeomLieS ψ μT (L.pureTensorLie θW θV)) (𝓝[>] 0)
      (𝓝 (L.Igeom ψ μTW θW θV)) := by
  obtain ⟨ι, hι, hconj, hweyl, hoff⟩ := L.exists_w1Class_embedding
  have := L.finite_gammaClass
  have := L.finite_w1Class
  have : Fintype L.GammaClass := Fintype.ofFinite _
  have : Fintype L.W1Class := Fintype.ofFinite _
  have hsum : ∀ s : ℝ, L.mGeomLieS ψ μT (L.pureTensorLie θW θV) s =
      ∑ c : L.W1Class, ((L.weylW1 (Quot.out c).1 : ℂ))⁻¹ *
        ∫ X : ↥(L.lieTorus (Quot.out (ι c)).1), L.gammaIntegrand ψ (L.pureTensorLie θW θV)
          (Quot.out (ι c)).1 s X ∂μT (Quot.out (ι c)) := fun s => by
    unfold mGeomLieS
    rw [tsum_fintype]
    refine (Fintype.sum_of_injective ι hι _ _ (fun c hc => ?_) (fun c => ?_)).symm
    · have h0 : ∀ X : ↥(L.lieTorus (Quot.out c).1),
          L.gammaIntegrand ψ (L.pureTensorLie θW θV) (Quot.out c).1 s X = 0 := fun X =>
        L.gammaIntegrand_eq_zero_of_not_cond4 ψ _ (Quot.out c) (hoff c hc) s X
      simp [h0]
    · rw [hweyl c]
  rw [show L.mGeomLieS ψ μT (L.pureTensorLie θW θV) = fun s : ℝ =>
      ∑ c : L.W1Class, ((L.weylW1 (Quot.out c).1 : ℂ))⁻¹ *
        ∫ X : ↥(L.lieTorus (Quot.out (ι c)).1), L.gammaIntegrand ψ (L.pureTensorLie θW θV)
          (Quot.out (ι c)).1 s X ∂μT (Quot.out (ι c)) from funext hsum]
  unfold Igeom
  rw [tsum_fintype]
  refine tendsto_finsetSum _ fun c _ => Tendsto.const_mul _ ?_
  obtain ⟨g, hg, hT⟩ := hconj c
  exact L.tendsto_integral_gammaIntegrand_of_eq_conj ψ hW hV2 hfW hθW hfV hμG hθV
    (Quot.out (ι c)) (Quot.out c) hg (hT.trans (L.map_conj_map_diagU _ g).symm) (hμT _)
    (hμTW _)

/-- `tendsto_mGeomLieS_pureTensorLie` with Waldspurger's measures taken from the data `I` of
2010 §7.2. -/
theorem tendsto_mGeomLieS_pureTensorLie_W1Input (hW : ¬ IsHypPlane L.QW)
    (hV2 : ¬ IsHypPlane L.QV)
    {μH : Measure ↥L.SOW} {fW θW : ↥L.soW → ℂ} (hfW : IsTestFn fW)
    (hθW : L.IsThetaFW1W ψ μH fW θW)
    {fV : ↥L.soV → ℂ} (hfV : L.IsVeryCuspidal fV) {μG : Measure ↥L.SOV}
    (hμG : μG.IsHaarMeasure) {θV : ↥L.soV → ℂ} (hθV : L.IsThetaFW1 ψ μG fV θV)
    (μT : ∀ T : L.GammaTorus, Measure ↥(L.lieTorus T.1))
    (hμT : ∀ T : L.GammaTorus, L.IsExpCompatT T.1 (μT T)) (I : L.W1Input ψ) :
    Tendsto (L.mGeomLieS ψ μT (L.pureTensorLie θW θV)) (𝓝[>] 0) (𝓝 (I.Igeom θW θV)) :=
  L.tendsto_mGeomLieS_pureTensorLie ψ hW hV2 hfW hθW hfV hμG hθV μT hμT I.μT I.hμT

end Sum

end LuoDatum

end GSpinGGP
