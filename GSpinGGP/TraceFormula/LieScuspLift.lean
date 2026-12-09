/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.AGExpHaar
import GSpinGGP.TraceFormula.CentralCharKer
import GSpinGGP.TraceFormula.LieScuspIntegral
import GSpinGGP.TraceFormula.LogAG

/-!
# Lie-algebra-to-group lift of strong cuspidality near `1`

For a `GGPData` without hyperbolic-plane factors and a small descent neighbourhood `(ω, Ω₀)` in
`𝔤⁰(F)`, a strongly cuspidal test function `g₀ ∈ S_scusp(𝔤⁰(F))` supported in `ω` lifts to a
strongly cuspidal function on `G(F)` supported in `A_G(F)·Ω₀` (cf. Waldspurger 2010 §6.2 Lemme,
p. 1205, for the group lift via `exp` at `x = 1`; here proved directly for the parabolic-integral
definition of strong cuspidality by reversing the filtration-Jacobian computation of
`TraceFormula/LieScuspIntegral.lean`).

* `GGPData.exists_nhds_mem_liePar_of_mul_AG_of_conj`: uniformly over all flag pairs `(FW, FV)`, if
  `X ∈ 𝔤⁰` is conjugate to a small element and `a e^X ∈ P(F)` with `a ∈ A_G(F)`, then `X ∈ 𝔭⁰`.
* `GGPData.liftGroupWith`: given `e : ω ≃ₜ Ω₀`, `α : A_G(F) → ℂ`, and `g₀ : 𝔤⁰(F) → ℂ`, sends
  `a · e X ↦ α a * g₀ X` on `A_G(F)·Ω₀` and `0` outside.
* `GGPData.isStronglyCuspidal_liftGroupWith`: if `g₀` is strongly cuspidal on `𝔤⁰(F)` and supported
  in a small descent neighbourhood `ω`, then `liftGroupWith e α g₀` is strongly cuspidal on `G(F)`.
* `GGPData.exists_scuspTestFn_liftLie_eq`: specialization with `α(a) = χ(a)⁻¹`, giving
  `f ∈ ScuspTestFn d χ` supported in `A_G(F)·Ω₀` with `d.liftLie ω f = g₀`.
* `GGPData.exists_testFn_scusp_lift_orbital`: specialization with `α = 1_{K_A}` for a compact open
  subgroup `K_A ≤ A_G(F)`, giving compactly supported strongly cuspidal `f₀` and test `f'₀` on
  `G(F)` whose orbital-kernel integral is a positive constant times the Lie orbital integral of
  `(g₀, g'₀)` (`exists_nhds_haar_restrict_AG_mul_exp_eq`).
-/

noncomputable section

open MeasureTheory Topology Filter CliffordAlgebra IsNilpotent
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-! ## 1. `P(F) ∩ A_G(F)·exp(ω) = A_G(F)·exp(ω ∩ 𝔭⁰)` on conjugates of small elements -/

section ParabolicLog

/-- Without hyperbolic planes, every element of `A_G(F)` acts trivially on both `W` and `V`. -/
theorem specP_fst_eq_one_and_specP_snd_eq_one_of_mem_AG (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) {a : ↥d.G} (ha : a ∈ d.AG) :
    specP d.QW (d.fst a) = 1 ∧ specP d.QV (d.snd a) = 1 := by
  classical
  obtain ⟨p, ⟨hp1, hp2⟩, rfl⟩ := ha
  have hW' : splitCentralGSpin d.QW = (scalarGSpin d.QW).range := by
    simp [splitCentralGSpin, hW]
  have hV' : splitCentralGSpin d.QV = (scalarGSpin d.QV).range := by
    simp [splitCentralGSpin, hV]
  rw [hW'] at hp1
  rw [hV'] at hp2
  obtain ⟨c₁, hc₁⟩ := hp1
  obtain ⟨c₂, hc₂⟩ := hp2
  exact ⟨by rw [fst_pair, ← hc₁, specP_scalarGSpin_eq_one],
    by rw [snd_pair, ← hc₂, specP_scalarGSpin_eq_one]⟩

/-- Near `0`, if `W ∈ 𝔤⁰` and `a e^W ∈ P(F)` for some `a ∈ A_G(F)` and any parabolic
`P = P_{F_W} × P_{F_V}`, then `W ∈ 𝔭⁰` (uniformly in the flags `FW`, `FV`): `a` acts trivially on
`W` and `V`, so `e^{ad W₁} ∈ flagStabEnd FW` and `e^{ad W₂} ∈ flagStabEnd FV`, and
`exists_nhds_mem_of_expA_mem` pulls back to `ad W₁ ∈ flagStabEnd FW` and
`ad W₂ ∈ flagStabEnd FV`. -/
theorem eventually_mem_liePar_of_mul_AG (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV) :
    ∀ᶠ W in 𝓝 (0 : d.ambient), W ∈ d.lie0 → ∀ a ∈ d.AG, ∀ g : ↥d.G,
      ((g : d.ambientˣ) : d.ambient) = expA F W →
      ∀ (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV),
        a * g ∈ d.parabolicP FW FV → W ∈ d.liePar FW FV := by
  haveI : IsModuleTopology F (Module.End F (Fin d.m → F)) := ⟨rfl⟩
  haveI : IsModuleTopology F (Module.End F d.V) := ⟨rfl⟩
  obtain ⟨UW, hUW, hsubW⟩ := exists_nhds_mem_of_expA_mem F (A := Module.End F (Fin d.m → F))
  obtain ⟨UV, hUV, hsubV⟩ := exists_nhds_mem_of_expA_mem F (A := Module.End F d.V)
  have hadWc : Continuous (adV d.QW) := IsModuleTopology.continuous_of_linearMap _
  have hadVc : Continuous (adV d.QV) := IsModuleTopology.continuous_of_linearMap _
  have e1 := (_root_.continuous_fst.tendsto (0 : d.ambient)).eventually
    (eventually_specP_eq_expA_adV (F := F) d.QW)
  have e2 := (_root_.continuous_snd.tendsto (0 : d.ambient)).eventually
    (eventually_specP_eq_expA_adV (F := F) d.QV)
  have e3 := ((hadWc.comp _root_.continuous_fst).tendsto' (0 : d.ambient) 0
    (by simp)).eventually hUW
  have e4 := ((hadVc.comp _root_.continuous_snd).tendsto' (0 : d.ambient) 0
    (by simp)).eventually hUV
  filter_upwards [eventually_expA_ambient d, e1, e2, e3, e4] with W h0 hPW hPV hWmem hVmem
    hW0 a ha g hg FW FV hP
  obtain ⟨hAW, hAV⟩ := d.specP_fst_eq_one_and_specP_snd_eq_one_of_mem_AG hW hV ha
  have hfst : (((d.fst g : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      expA F W.1 := by rw [← h0.1, ← hg]; rfl
  have hsnd : (((d.snd g : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) =
      expA F W.2 := by rw [← h0.2, ← hg]; rfl
  have hPgW : ((specP d.QW (d.fst g) : (Fin d.m → F) ≃ₗ[F] (Fin d.m → F)) :
      Module.End F (Fin d.m → F)) = expA F (adV d.QW W.1) := hPW hW0.1.1 (d.fst g) hfst
  have hPgV : ((specP d.QV (d.snd g) : d.V ≃ₗ[F] d.V) : Module.End F d.V) =
      expA F (adV d.QV W.2) := hPV hW0.2.1 (d.snd g) hsnd
  have hP1 : specP d.QW (d.fst g) = specP d.QW (d.fst (a * g)) := by
    rw [map_mul, map_mul, hAW, one_mul]
  have hP2 : specP d.QV (d.snd g) = specP d.QV (d.snd (a * g)) := by
    rw [map_mul, map_mul, hAV, one_mul]
  have hSW : adV d.QW W.1 ∈ flagStabEnd FW :=
    hsubW _ hWmem (flagStabEnd FW) (hPgW ▸ hP1 ▸ specP_mem_flagStabEnd hP.1)
  have hSV : adV d.QV W.2 ∈ flagStabEnd FV :=
    hsubV _ hVmem (flagStabEnd FV) (hPgV ▸ hP2 ▸ specP_mem_flagStabEnd hP.2)
  exact ⟨hW0, ⟨hW0.1, hSW.1⟩, ⟨hW0.2, hSV.1⟩⟩

/-- **`e^X ∈ A_G(F)·P(F)` forces `X ∈ 𝔭⁰` for `X ∈ 𝔤⁰` conjugate to a small element**, uniformly
in the flag pair `(FW, FV)` (no hyperbolic planes).  With `0 < ‖m‖ < 1` and `n = m^k`,
`e^{nX} = (e^X)^n = a^{-n} (a e^X)^n ∈ A_G(F)·P(F)` (`exists_nhds_expA_nsmul_conj`; `a` is
central) and `nX → 0`, so `nX ∈ 𝔭⁰` (`eventually_mem_liePar_of_mul_AG`), hence `X ∈ 𝔭⁰`. -/
theorem exists_nhds_mem_liePar_of_mul_AG_of_conj (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (g₀ : ↥d.G), ∀ Y ∈ ω₀,
      ((g₀ : d.ambientˣ) : d.ambient) * Y * ((g₀⁻¹ : d.ambientˣ) : d.ambient) ∈ d.lie0 →
      ∀ a ∈ d.AG, ∀ g : ↥d.G, ((g : d.ambientˣ) : d.ambient) =
        expA F (((g₀ : d.ambientˣ) : d.ambient) * Y * ((g₀⁻¹ : d.ambientˣ) : d.ambient)) →
      ∀ (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV),
        a * g ∈ d.parabolicP FW FV →
        ((g₀ : d.ambientˣ) : d.ambient) * Y * ((g₀⁻¹ : d.ambientˣ) : d.ambient) ∈
          d.liePar FW FV := by
  obtain ⟨U, hU, hpow⟩ := exists_nhds_expA_nsmul_conj F (A := d.ambient)
  obtain ⟨U₁, hU₁, hlog⟩ := (d.eventually_mem_liePar_of_mul_AG hW hV).exists_mem
  refine ⟨U, hU, fun g₀ Y hY hX0 a ha g hg FW FV hag => ?_⟩
  set X := ((g₀ : d.ambientˣ) : d.ambient) * Y * ((g₀⁻¹ : d.ambientˣ) : d.ambient)
  obtain ⟨m, hm0, hm1⟩ := exists_natCast_norm_lt_one F
  have ht : Tendsto (fun k : ℕ => ((m : F) ^ k) • X) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hm1).smul_const X
    rwa [zero_smul] at this
  obtain ⟨k, hk⟩ := (ht.eventually_mem hU₁).exists
  have hn : ((m : F) ^ k) • X = (m ^ k : ℕ) • X := by
    rw [← Nat.cast_smul_eq_nsmul F, Nat.cast_pow]
  rw [hn] at hk
  have hcomm : Commute a g := Subgroup.mem_center_iff.mp (d.AG_le_center ha) g |>.symm
  have hgn : g ^ (m ^ k) = (a⁻¹) ^ (m ^ k) * (a * g) ^ (m ^ k) := by
    rw [hcomm.mul_pow, ← mul_assoc, inv_pow, inv_mul_cancel, one_mul]
  have hval : ((((g ^ (m ^ k) : ↥d.G)) : d.ambientˣ) : d.ambient) =
      expA F ((m ^ k : ℕ) • X) := by
    rw [hpow (g₀ : d.ambientˣ) Y hY, ← hg]
    simp
  have hmemP : a ^ (m ^ k) * g ^ (m ^ k) ∈ d.parabolicP FW FV := by
    rw [hgn, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
    exact (d.parabolicP FW FV).pow_mem hag _
  have hnX : (m ^ k : ℕ) • X ∈ d.lie0 := d.lie0.smul_of_tower_mem _ hX0
  have hpar := hlog _ hk hnX _ (d.AG.pow_mem ha _) _ hval FW FV hmemP
  rw [← hn] at hpar
  have hne : ((m : F) ^ k) ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp hm0)
  have e : X = ((m : F) ^ k)⁻¹ • (((m : F) ^ k) • X) := by
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [e]
  exact (d.liePar FW FV).smul_mem _ hpar

end ParabolicLog

/-! ## 2. The lift `liftGroupWith` on `A_G(F)·Ω₀` and its strong cuspidality -/

section LiftGroup

/-- **Lift of a Lie-algebra function to `G(F)` on `A_G(F)·Ω₀`**: given a homeomorphism
`e : ω ≃ₜ Ω₀`, a factor `α : A_G(F) → ℂ`, and `g₀ : 𝔤⁰(F) → ℂ`, sends `a · e X ↦ α a * g₀ X` on
`A_G(F)·Ω₀` and `0` outside.
For `α = 1` near `1` this is `φ ∘ log` of Waldspurger 2010, §6.2 Lemme (pp. 1205–1207); the factor
`α` on `A_G(F)` is an addition made here and is not part of that lemma. -/
def liftGroupWith {ω : Set ↥d.lieZero} {Ω₀ : Set ↥d.G} (e : ↥ω ≃ₜ ↥Ω₀)
    (α : ↥d.AG → ℂ) (g₀ : ↥d.lieZero → ℂ) (x : ↥d.G) : ℂ :=
  open Classical in
  if h : ∃ p : ↥d.AG × ↥ω, (p.1 : ↥d.G) * ((e p.2 : ↥Ω₀) : ↥d.G) = x
  then α h.choose.1 * g₀ h.choose.2
  else 0

/-- The products `a · e X`, `a ∈ A_G(F)`, `X ∈ ω`, are exactly `A_G(F)·Ω₀`. -/
theorem range_mul_homeomorph_eq_AG_mul {ω : Set ↥d.lieZero} {Ω₀ : Set ↥d.G} (e : ↥ω ≃ₜ ↥Ω₀) :
    Set.range (fun p : ↥d.AG × ↥ω => (p.1 : ↥d.G) * ((e p.2 : ↥Ω₀) : ↥d.G)) =
      (d.AG : Set ↥d.G) * Ω₀ := by
  ext x
  constructor
  · rintro ⟨⟨a, X⟩, rfl⟩
    exact ⟨a, a.property, (e X : ↥d.G), (e X).property, rfl⟩
  · rintro ⟨a, ha, y, hy, rfl⟩
    refine ⟨(⟨a, ha⟩, e.symm ⟨y, hy⟩), ?_⟩
    simp

/-- `liftGroupWith e α g₀ (a · e X) = α a · g₀ X` when `(a, X) ↦ a · e X` is injective. -/
theorem liftGroupWith_mul {ω : Set ↥d.lieZero} {Ω₀ : Set ↥d.G} (e : ↥ω ≃ₜ ↥Ω₀)
    (hinj : Function.Injective (fun p : ↥d.AG × ↥ω => (p.1 : ↥d.G) * ((e p.2 : ↥Ω₀) : ↥d.G)))
    (α : ↥d.AG → ℂ) (g₀ : ↥d.lieZero → ℂ) (a : ↥d.AG) (X : ↥ω) :
    d.liftGroupWith e α g₀ ((a : ↥d.G) * ((e X : ↥Ω₀) : ↥d.G)) = α a * g₀ X := by
  classical
  have h : ∃ p : ↥d.AG × ↥ω, (p.1 : ↥d.G) * ((e p.2 : ↥Ω₀) : ↥d.G) =
      (a : ↥d.G) * ((e X : ↥Ω₀) : ↥d.G) := ⟨(a, X), rfl⟩
  unfold liftGroupWith
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have heq : h.choose = (a, X) := hinj h.choose_spec
  rw [heq]

/-- `liftGroupWith e α g₀` vanishes off `A_G(F)·Ω₀`. -/
theorem liftGroupWith_of_notMem {ω : Set ↥d.lieZero} {Ω₀ : Set ↥d.G} (e : ↥ω ≃ₜ ↥Ω₀)
    (α : ↥d.AG → ℂ) (g₀ : ↥d.lieZero → ℂ) {x : ↥d.G}
    (hx : x ∉ (d.AG : Set ↥d.G) * Ω₀) :
    d.liftGroupWith e α g₀ x = 0 := by
  classical
  have h : ¬ ∃ p : ↥d.AG × ↥ω, (p.1 : ↥d.G) * ((e p.2 : ↥Ω₀) : ↥d.G) = x := by
    rw [← d.range_mul_homeomorph_eq_AG_mul e] at hx
    exact hx
  unfold liftGroupWith
  exact dite_eq_right_of_eq_false (eq_false h)

/-- The support of `liftGroupWith e α g₀` lies in `A_G(F)·Ω₀`. -/
theorem support_liftGroupWith_subset {ω : Set ↥d.lieZero} {Ω₀ : Set ↥d.G} (e : ↥ω ≃ₜ ↥Ω₀)
    (α : ↥d.AG → ℂ) (g₀ : ↥d.lieZero → ℂ) :
    Function.support (d.liftGroupWith e α g₀) ⊆ (d.AG : Set ↥d.G) * Ω₀ := fun _ hx =>
  by_contra fun h => hx (d.liftGroupWith_of_notMem e α g₀ h)

/-- `liftGroupWith e α g₀` is locally constant when `(a, X) ↦ a · e X` is an open embedding onto
the closed set `A_G(F)·Ω₀` and both `α` and `g₀` are locally constant. -/
theorem isLocallyConstant_liftGroupWith {ω : Set ↥d.lieZero} {Ω₀ : Set ↥d.G}
    (hω : d.IsLieDescentNbhd ω Ω₀) (e : ↥ω ≃ₜ ↥Ω₀)
    (hopen : IsOpenEmbedding (fun p : ↥d.AG × ↥ω => (p.1 : ↥d.G) * ((e p.2 : ↥Ω₀) : ↥d.G)))
    {α : ↥d.AG → ℂ} (hα : IsLocallyConstant α) {g₀ : ↥d.lieZero → ℂ}
    (hg₀ : IsLocallyConstant g₀) :
    IsLocallyConstant (d.liftGroupWith e α g₀) := by
  set Ψ : ↥d.AG × ↥ω → ↥d.G := fun p => (p.1 : ↥d.G) * ((e p.2 : ↥Ω₀) : ↥d.G)
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  by_cases hx : x ∈ (d.AG : Set ↥d.G) * Ω₀
  · rw [← d.range_mul_homeomorph_eq_AG_mul e] at hx
    obtain ⟨⟨a, X⟩, rfl⟩ := hx
    obtain ⟨UA, hUAo, haUA, hαc⟩ := (IsLocallyConstant.iff_exists_open (f := α)).mp hα a
    obtain ⟨Uω, hUωo, hXUω, hg₀c⟩ :=
      (IsLocallyConstant.iff_exists_open (f := g₀ ∘ Subtype.val)).mp
        (hg₀.comp_continuous continuous_subtypeVal) X
    refine ⟨Ψ '' (UA ×ˢ Uω), hopen.isOpenMap _ (hUAo.prod hUωo), ⟨(a, X), ⟨haUA, hXUω⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨a', X'⟩, ⟨ha', hX'⟩, rfl⟩
    rw [d.liftGroupWith_mul e hopen.injective α g₀ a' X',
      d.liftGroupWith_mul e hopen.injective α g₀ a X, hαc a' ha']
    exact congrArg (α a * ·) (hg₀c X' hX')
  · refine ⟨((d.AG : Set ↥d.G) * Ω₀)ᶜ, hω.isInvariantClopen.2.1.isOpen_compl, hx, fun y hy => ?_⟩
    rw [d.liftGroupWith_of_notMem e α g₀ hy, d.liftGroupWith_of_notMem e α g₀ hx]

/-- `liftLie ω (liftGroupWith e α g₀) = g₀` when `α 1 = 1` and `supp g₀ ⊆ ω`. -/
theorem liftLie_liftGroupWith {ω : Set ↥d.lieZero} {Ω₀ : Set ↥d.G} (e : ↥ω ≃ₜ ↥Ω₀)
    (he : ∀ X : ↥ω, ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) =
      expA F ((X : ↥d.lieZero) : d.ambient))
    (hinj : Function.Injective (fun p : ↥d.AG × ↥ω => (p.1 : ↥d.G) * ((e p.2 : ↥Ω₀) : ↥d.G)))
    {α : ↥d.AG → ℂ} (hα1 : α 1 = 1) {g₀ : ↥d.lieZero → ℂ}
    (hsupp : Function.support g₀ ⊆ ω) :
    d.liftLie ω (d.liftGroupWith e α g₀) = g₀ := by
  funext X
  by_cases hX : X ∈ ω
  · rw [d.liftLie_eq _ hX (he ⟨X, hX⟩)]
    have h1 : ((e ⟨X, hX⟩ : ↥Ω₀) : ↥d.G) = ((1 : ↥d.AG) : ↥d.G) * ((e ⟨X, hX⟩ : ↥Ω₀) : ↥d.G) := by
      simp
    rw [h1, d.liftGroupWith_mul e hinj α g₀ 1 ⟨X, hX⟩, hα1, one_mul]
  · rw [d.liftLie_of_notMem _ hX]
    exact (Function.notMem_support.mp fun h => hX (hsupp h)).symm

/-- `parabolicU FW FV ≤ parabolicP FW FV`. -/
private theorem parabolicU_le_parabolicP (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    d.parabolicU FW FV ≤ d.parabolicP FW FV := fun _ hu =>
  ⟨flagUnip_le_flagStab FW hu.1, flagUnip_le_flagStab FV hu.2⟩

/-- **Strong cuspidality of the group lift `liftGroupWith e α g₀`** (converse of
`LieScuspIntegral.lean`): for a descent neighbourhood `(ω, Ω₀)` where `(a, X) ↦ a · e X` is an open
embedding and `a · e X ∈ P(F)` implies `X ∈ 𝔭⁰` (uniformly in proper parabolics `P = MU`), if
`g₀ ∈ S_scusp(𝔤⁰(F))` is supported in `ω` and `α : A_G(F) → ℂ` is locally constant, then
`liftGroupWith e α g₀` is strongly cuspidal on `G(F)`.

Proof: for any proper `P = MU` and `p ∈ P(F)`, either `pU(F)` misses `A_G(F)·Ω₀` (integrand `0`),
or after left-translating `p` inside `pU(F)`, `p = a e^X ∈ P(F) ∩ A_G(F)·Ω₀`.  Then `X ∈ 𝔭⁰`, so
`X + 𝔲(F) ⊆ ω` (`add_lieUnip_mem_iff`), and the map `Ψ(N) = log(e^{-X} e^{X+N})` on `𝔲(F)` pushes
`μ = addHaar` to `c • μ` (`c > 0`, `isAddHaarMeasure_map_of_filtration`), while `exp : 𝔲 ≃ₜ U(F)`
pushes `μ` to `c' • du` (`c' > 0`, `exists_map_expHomeomorph_eq_smul`).  Since
`f(p e^{Ψ(N)}) = α(a) g₀(X + N)`, both integrability and vanishing of `∫_{U(F)} f(pu) du` follow
directly from `d.IsLieScusp g₀` without surjectivity of `Ψ`. -/
theorem isStronglyCuspidal_liftGroupWith {ω : Set ↥d.lieZero} {Ω₀ : Set ↥d.G}
    (hω : d.IsLieDescentNbhd ω Ω₀) (e : ↥ω ≃ₜ ↥Ω₀)
    (he : ∀ X : ↥ω, ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) =
      expA F ((X : ↥d.lieZero) : d.ambient))
    (hopen : IsOpenEmbedding (fun p : ↥d.AG × ↥ω => (p.1 : ↥d.G) * ((e p.2 : ↥Ω₀) : ↥d.G)))
    (hpar : ∀ (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) (a : ↥d.AG) (X : ↥ω),
      (a : ↥d.G) * ((e X : ↥Ω₀) : ↥d.G) ∈ d.parabolicP FW FV →
      ((X : ↥d.lieZero) : d.ambient) ∈ d.liePar FW FV)
    {α : ↥d.AG → ℂ} (hα : IsLocallyConstant α) {g₀ : ↥d.lieZero → ℂ}
    (hg₀ : d.IsLieScusp g₀) :
    IsStronglyCuspidal d (d.liftGroupWith e α g₀) := by
  haveI := isTopologicalRing_of_moduleTopology F d.ambient
  haveI := t2Space_of_moduleTopology F d.ambient
  haveI : ContinuousSMul F d.ambient := IsModuleTopology.toContinuousSMul F d.ambient
  set f := d.liftGroupWith e α g₀ with hfdef
  have hfc : Continuous f :=
    (d.isLocallyConstant_liftGroupWith hω e hopen hα hg₀.1.1).continuous
  intro FW FV hP p hp
  haveI := submodule_isTopologicalAddGroup (d.lieUnip FW FV)
  obtain ⟨hlc, -, -, hsc, -⟩ := submodule_topology (d.lieUnip FW FV)
  obtain ⟨eU, heU, heU'⟩ := d.exists_homeomorph_lieUnip_parabolicU FW FV
  haveI : LocallyCompactSpace ↥(d.parabolicU FW FV) :=
    eU.symm.isClosedEmbedding.locallyCompactSpace
  haveI : SecondCountableTopology ↥(d.parabolicU FW FV) :=
    eU.symm.isEmbedding.secondCountableTopology
  by_cases hex : ∃ u₀ : ↥(d.parabolicU FW FV), p * (u₀ : ↥d.G) ∈ (d.AG : Set ↥d.G) * Ω₀
  · obtain ⟨u₀, hu₀⟩ := hex
    set p' : ↥d.G := p * (u₀ : ↥d.G) with hp'def
    have hp'P : p' ∈ d.parabolicP FW FV :=
      (d.parabolicP FW FV).mul_mem hp (d.parabolicU_le_parabolicP FW FV u₀.property)
    -- Reduce from `p` to `p' = p * u₀` by left invariance of Haar measure on `U(F)`.
    suffices h' : Integrable (fun u : ↥(d.parabolicU FW FV) => f (p' * u)) Measure.haar ∧
        ∫ u : ↥(d.parabolicU FW FV), f (p' * u) ∂Measure.haar = 0 by
      have hshift : (fun u : ↥(d.parabolicU FW FV) => f (p' * u)) =
          fun u : ↥(d.parabolicU FW FV) => f (p * ((u₀ * u : ↥(d.parabolicU FW FV)) : ↥d.G)) := by
        funext u; simp only [hp'def, Subgroup.coe_mul, mul_assoc]
      rw [hshift] at h'
      refine ⟨((measurePreserving_mul_left Measure.haar u₀).integrable_comp_emb
        (Homeomorph.mulLeft u₀).measurableEmbedding).mp h'.1, ?_⟩
      rw [← integral_mul_left_eq_self (fun u : ↥(d.parabolicU FW FV) => f (p * u)) u₀]
      exact h'.2
    -- Decompose `p' = a * e X` with `X ∈ ω ∩ 𝔭⁰`.
    rw [← d.range_mul_homeomorph_eq_AG_mul e] at hu₀
    obtain ⟨⟨a, X⟩, hp'eq⟩ := hu₀
    change (a : ↥d.G) * ((e X : ↥Ω₀) : ↥d.G) = p' at hp'eq
    have hXpar : ((X : ↥d.lieZero) : d.ambient) ∈ d.liePar FW FV :=
      hpar FW FV a X (hp'eq.symm ▸ hp'P)
    have hXNω : ∀ N : ↥(d.lieUnip FW FV),
        (⟨((X : ↥d.lieZero) : d.ambient) + N,
          d.lie0.add_mem X.val.property (d.lieUnip_le_lie0 FW FV N.property)⟩ : ↥d.lieZero) ∈ ω :=
      fun N => (IsLieDescentNbhd.add_lieUnip_mem_iff d hω FW FV hXpar N).2 X.property
    -- Filtration-preserving change of variables `Ψ(N) = log(e^{-X} e^{X+N})` on `𝔲(F)`.
    set XN : ↥(d.lieUnip FW FV) → ↥ω := fun N =>
      ⟨⟨((X : ↥d.lieZero) : d.ambient) + N,
        d.lie0.add_mem X.val.property (d.lieUnip_le_lie0 FW FV N.property)⟩, hXNω N⟩ with hXNdef
    have hXNc : Continuous XN :=
      ((continuous_const.add continuous_subtypeVal).subtype_mk _).subtype_mk _
    set γ : ↥(d.lieUnip FW FV) → ↥d.G := fun N => (e (XN N) : ↥d.G) with hγdef
    have hγ : ∀ N : ↥(d.lieUnip FW FV), (((γ N : ↥d.G) : d.ambientˣ) : d.ambient) =
        expA F (((X : ↥d.lieZero) : d.ambient) + (N : d.ambient)) := fun N => he (XN N)
    have hγc : Continuous γ := continuous_subtypeVal.comp (e.continuous.comp hXNc)
    set g : ↥d.G := (e X : ↥d.G) with hgdef
    have hg : (((g : ↥d.G) : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieZero) : d.ambient) :=
      he X
    set uN : ↥(d.lieUnip FW FV) → ↥(d.parabolicU FW FV) := fun N =>
      ⟨g⁻¹ * γ N, d.inv_mul_mem_parabolicU_of_expA hXpar N.property hg (hγ N)⟩ with huNdef
    have huNc : Continuous uN := (continuous_const.mul hγc).subtype_mk _
    set Ψ : ↥(d.lieUnip FW FV) → ↥(d.lieUnip FW FV) := fun N => eU.symm (uN N) with hΨdef
    have hΨ : ∀ N, ((Ψ N : ↥(d.lieUnip FW FV)) : d.ambient) =
        log ((((g⁻¹ * γ N : ↥d.G) : d.ambientˣ) : d.ambient)) := fun N => heU' (uN N)
    have hΨc : Continuous Ψ := eU.symm.continuous.comp huNc
    have hΨinj : Function.Injective Ψ := by
      intro N N' h
      have h1 : uN N = uN N' := eU.symm.injective h
      have h2 : γ N = γ N' := mul_left_cancel (congrArg Subtype.val h1)
      have h3 : XN N = XN N' := e.injective (Subtype.ext h2)
      have h4 := congrArg (fun Z : ↥ω => ((Z : ↥d.lieZero) : d.ambient)) h3
      simp only [hXNdef, add_right_inj] at h4
      exact Subtype.ext h4
    set Fil : ℕ → Submodule F ↥(d.lieUnip FW FV) := fun k =>
      (d.wtFilAmb FW FV ((k : ℤ) + 1)).comap (d.lieUnip FW FV).subtype with hFildef
    have hmemFil : ∀ k (N : ↥(d.lieUnip FW FV)),
        N ∈ Fil k ↔ (N : d.ambient) ∈ d.wtFilAmb FW FV ((k : ℤ) + 1) := fun _ _ => Iff.rfl
    have hanti : Antitone Fil := fun _ _ hab =>
      Submodule.comap_mono (d.wtFilAmb_anti FW FV (by omega))
    have h0 : Fil 0 = ⊤ := by
      rw [eq_top_iff]
      intro N _
      rw [hmemFil, Nat.cast_zero, zero_add]
      exact d.fst_mem_wtFil_one_of_mem_lieUnip N.property
    obtain ⟨m, hm⟩ := d.exists_wtFilAmb_eq_bot FW FV
    have hn : Fil m = ⊥ := by
      rw [eq_bot_iff]
      intro N hN
      rw [hmemFil] at hN
      have := d.wtFilAmb_anti FW FV (by omega : (m : ℤ) ≤ m + 1) hN
      rw [hm, Submodule.mem_bot] at this
      exact (Submodule.mem_bot F).2 (Subtype.ext this)
    have hpres : ∀ k, ∀ y ∈ Fil k, Ψ y ∈ Fil k := fun k y hy => by
      rw [hmemFil, hΨ]
      exact log_inv_mul_expA_mem hXpar hg hγ (by omega) hy
    have hadd : ∀ k x, ∀ y ∈ Fil k, Ψ (x + y) - Ψ x - Ψ y ∈ Fil (k + 1) := fun k x y hy => by
      rw [hmemFil]
      simp only [Submodule.coe_sub, hΨ]
      have := log_inv_mul_expA_add_mem hXpar hg hγ (by omega) x hy
      push_cast
      rwa [add_assoc] at this
    have hsmul : ∀ k (c : F), ∀ y ∈ Fil k, Ψ (c • y) - c • Ψ y ∈ Fil (k + 1) :=
      fun k c y hy => by
        rw [hmemFil]
        simp only [Submodule.coe_sub, Submodule.coe_smul, hΨ]
        have := log_inv_mul_expA_smul_mem hXpar hg hγ (by omega) c hy
        push_cast
        rwa [add_assoc] at this
    set μ : Measure ↥(d.lieUnip FW FV) := Measure.addHaar with hμdef
    haveI : (μ.map Ψ).IsAddHaarMeasure :=
      isAddHaarMeasure_map_of_filtration m Fil hanti h0 hn hΨc hΨinj hpres hadd hsmul μ
    set c : NNReal := Measure.addHaarScalarFactor (μ.map Ψ) μ
    have hc0 : c ≠ 0 := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (μ.map Ψ) μ).ne'
    have hc : μ.map Ψ = c • μ := Measure.isAddLeftInvariant_eq_smul _ _
    obtain ⟨c', hc'0, hc'⟩ := d.exists_map_expHomeomorph_eq_smul eU heU heU' μ Measure.haar
    -- Compare integrands `Gf(Ψ N) = α(a) g₀(X + N)`.
    set Hu : ↥(d.parabolicU FW FV) → ℂ := fun u => f (p' * u) with hHudef
    have hHuc : Continuous Hu := hfc.comp (continuous_const.mul continuous_subtypeVal)
    set Gf : ↥(d.lieUnip FW FV) → ℂ := fun M => Hu (eU M) with hGfdef
    have hGfc : Continuous Gf := hHuc.comp eU.continuous
    have hintEq : ∀ N : ↥(d.lieUnip FW FV), Gf (Ψ N) = α a * g₀ (XN N).val := by
      intro N
      have harg : p' * (eU (Ψ N) : ↥d.G) = (a : ↥d.G) * ((e (XN N) : ↥Ω₀) : ↥d.G) := by
        rw [← hp'eq, hΨdef, Homeomorph.apply_symm_apply]
        simp only [huNdef, hgdef, hγdef, mul_assoc, mul_inv_cancel_left]
      simp only [hGfdef, hHudef, harg]
      exact d.liftGroupWith_mul e hopen.injective α g₀ a (XN N)
    obtain ⟨hg₀int, hg₀zero⟩ := hg₀.2 FW FV hP X.val hXpar μ inferInstance
    have hcomp_int : Integrable (Gf ∘ Ψ) μ := by
      have heq : Gf ∘ Ψ = fun N => α a * g₀ (XN N).val := funext hintEq
      rw [heq]
      exact hg₀int.const_mul (α a)
    have hGf_int : Integrable Gf μ := by
      have h1 : Integrable Gf (μ.map Ψ) :=
        (integrable_map_measure hGfc.aestronglyMeasurable hΨc.aemeasurable).mpr hcomp_int
      rw [hc] at h1
      exact (integrable_smul_measure (by exact_mod_cast hc0) ENNReal.coe_ne_top).mp h1
    have hHu_int : Integrable Hu Measure.haar := by
      have h1 : Integrable Hu (μ.map eU) :=
        (integrable_map_measure hHuc.aestronglyMeasurable eU.continuous.aemeasurable).mpr hGf_int
      rw [hc'] at h1
      exact (integrable_smul_measure (by exact_mod_cast hc'0) ENNReal.coe_ne_top).mp h1
    have hzero : ∫ M, Gf M ∂(μ.map Ψ) = 0 := by
      rw [integral_map hΨc.aemeasurable hGfc.aestronglyMeasurable]
      simp_rw [hintEq]
      rw [integral_const_mul, hg₀zero, mul_zero]
    rw [hc, integral_smul_nnreal_measure] at hzero
    have hGf_zero : ∫ M, Gf M ∂μ = 0 :=
      (smul_eq_zero.mp hzero).resolve_left hc0
    have hHu_zero : ∫ u, Hu u ∂(μ.map eU) = 0 := by
      rw [integral_map eU.continuous.aemeasurable hHuc.aestronglyMeasurable]
      exact hGf_zero
    rw [hc', integral_smul_nnreal_measure] at hHu_zero
    refine ⟨hHu_int, (smul_eq_zero.mp hHu_zero).resolve_left hc'0⟩
  · push Not at hex
    have hz : (fun u : ↥(d.parabolicU FW FV) => f (p * u)) = 0 :=
      funext fun u => d.liftGroupWith_of_notMem e α g₀ (hex u)
    rw [hz]
    exact ⟨integrable_zero _ _ _, integral_zero _ _⟩

end LiftGroup

/-! ## 3. Specializations: `ScuspTestFn d χ` and compactly supported `testFunctions ↥d.G` -/

section Specializations

/-- A central character `χ : A_G(F) → 𝕊¹` is locally constant (`χ.isOpen_ker`). -/
theorem isLocallyConstant_centralCharOn_inv (χ : CentralCharOn d) :
    IsLocallyConstant (fun a : ↥d.AG => (((χ.toHom a)⁻¹ : Circle) : ℂ)) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro a
  refine ⟨(fun b => a * b) '' (χ.toHom.ker : Set ↥d.AG),
    (Homeomorph.mulLeft a).isOpenMap _ χ.isOpen_ker, ⟨1, χ.toHom.ker.one_mem, mul_one a⟩, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  have hk1 : χ.toHom k = 1 := hk
  rw [map_mul, hk1, mul_one]

/-- **Lie-algebra-to-group lift into `ScuspTestFn d χ`**: for a triple without hyperbolic-plane
factors and any central character `χ`, there is a neighbourhood `ω₀` of `0` such that for every
descent neighbourhood `(ω, Ω₀)` with `ω ⊆ ω₀^{G(F)}` and every strongly cuspidal
`g₀ ∈ S_scusp(𝔤⁰(F))` supported in `ω`, there exists `f ∈ ScuspTestFn d χ` supported in
`A_G(F)·Ω₀` with `d.liftLie ω f = g₀`. -/
theorem exists_scuspTestFn_liftLie_eq (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
      ∀ g₀ : ↥d.lieZero → ℂ, d.IsLieScusp g₀ → Function.support g₀ ⊆ ω →
        ∃ f ∈ ScuspTestFn d χ, Function.support f ⊆ (d.AG : Set ↥d.G) * Ω₀ ∧
          d.liftLie ω f = g₀ := by
  obtain ⟨ω₁, hω₁, hopen⟩ := d.exists_nhds_isOpenEmbedding_AG_mul_exp
  obtain ⟨ω₂, hω₂, hpar⟩ := d.exists_nhds_mem_liePar_of_mul_AG_of_conj hW hV
  refine ⟨ω₁ ∩ ω₂, inter_mem hω₁ hω₂, fun ω Ω₀ hω hsmall g₀ hg₀ hsupp => ?_⟩
  obtain ⟨e, he⟩ := hω.exp_homeo
  have hΨopen := hopen ω Ω₀ hω (hsmall.of_inter_left _) e he
  set α : ↥d.AG → ℂ := fun a => (((χ.toHom a)⁻¹ : Circle) : ℂ) with hαdef
  have hα : IsLocallyConstant α := d.isLocallyConstant_centralCharOn_inv χ
  have hpar' : ∀ (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) (a : ↥d.AG) (X : ↥ω),
      (a : ↥d.G) * ((e X : ↥Ω₀) : ↥d.G) ∈ d.parabolicP FW FV →
      ((X : ↥d.lieZero) : d.ambient) ∈ d.liePar FW FV := by
    intro FW FV a X hP
    obtain ⟨g₀', Y, hY, hXY⟩ := (hsmall.of_inter_right _) X.val X.property
    have h1 := hpar g₀' Y hY (hXY ▸ X.val.property) a a.property (e X : ↥d.G)
      (hXY ▸ he X) FW FV hP
    rwa [← hXY] at h1
  refine ⟨d.liftGroupWith e α g₀, ⟨?_, ?_, ?_, ?_⟩, d.support_liftGroupWith_subset e α g₀, ?_⟩
  · exact d.isLocallyConstant_liftGroupWith hω e hΨopen hα hg₀.1.1
  · -- `IsChiEquivariant d χ`
    intro a x
    by_cases hx : x ∈ (d.AG : Set ↥d.G) * Ω₀
    · rw [← d.range_mul_homeomorph_eq_AG_mul e] at hx
      obtain ⟨⟨b, X⟩, rfl⟩ := hx
      have hmul : (a : ↥d.G) * ((b : ↥d.G) * ((e X : ↥Ω₀) : ↥d.G)) =
          ((a * b : ↥d.AG) : ↥d.G) * ((e X : ↥Ω₀) : ↥d.G) := by
        simp [mul_assoc]
      rw [hmul, d.liftGroupWith_mul e hΨopen.injective α g₀ (a * b) X,
        d.liftGroupWith_mul e hΨopen.injective α g₀ b X]
      simp only [hαdef, map_mul, mul_inv, Circle.coe_mul]
      ring
    · have hax : (a : ↥d.G) * x ∉ (d.AG : Set ↥d.G) * Ω₀ := by
        intro h
        obtain ⟨b, hb, y, hy, hby⟩ := h
        refine hx ⟨a⁻¹ * b, d.AG.mul_mem (d.AG.inv_mem a.property) hb, y, hy, ?_⟩
        change ((a : ↥d.G)⁻¹ * b) * y = x
        change b * y = (a : ↥d.G) * x at hby
        rw [mul_assoc, hby, inv_mul_cancel_left]
      rw [d.liftGroupWith_of_notMem e α g₀ hax, d.liftGroupWith_of_notMem e α g₀ hx, mul_zero]
  · -- `HasCompactSupportModAG`
    set S : Set ↥ω := Subtype.val ⁻¹' tsupport g₀
    have hSc : IsCompact S := by
      have hsub : tsupport g₀ ⊆ ω :=
        closure_minimal hsupp hω.isClosed
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, Set.inter_eq_right.2 hsub]
      exact hg₀.1.2
    refine ⟨(fun X : ↥ω => ((e X : ↥Ω₀) : ↥d.G)) '' S,
      hSc.image (continuous_subtypeVal.comp e.continuous), fun x hx => ?_⟩
    have hxΩ := d.support_liftGroupWith_subset e α g₀ hx
    rw [← d.range_mul_homeomorph_eq_AG_mul e] at hxΩ
    obtain ⟨⟨a, X⟩, rfl⟩ := hxΩ
    rw [Function.mem_support, d.liftGroupWith_mul e hΨopen.injective α g₀ a X] at hx
    have hg₀X : g₀ X.val ≠ 0 := right_ne_zero_of_mul hx
    exact ⟨a, a.property, (e X : ↥d.G), ⟨X, subset_tsupport g₀ hg₀X, rfl⟩, rfl⟩
  · exact d.isStronglyCuspidal_liftGroupWith hω e he hΨopen hpar' hα hg₀
  · exact d.liftLie_liftGroupWith e he hΨopen.injective (by simp [hαdef]) hsupp

/-- **Compactly supported strongly cuspidal lift and orbital-kernel identity**: for a triple
without hyperbolic-plane factors, there is a neighbourhood `ω₀` of `0` such that for every descent
neighbourhood `(ω, Ω₀)` with `ω ⊆ ω₀^{G(F)}`, every `g₀ ∈ S_scusp(𝔤⁰(F))` supported in `ω`, and
every test function `g'₀` supported in `ω`, there exist compactly supported `f₀, f'₀ ∈ C_c^∞(G(F))`
and `c > 0` such that `f₀` is strongly cuspidal (`∫_U f₀(pu) du = 0` for proper `P = MU`) and for
every `x ∈ G(F)`,
`∫_{G(F)} f₀(x⁻¹ g x) f'₀(g) dg = c · ∫_{𝔤⁰(F)} g₀(x⁻¹ X x) g'₀(X) dX`. -/
theorem exists_testFn_scusp_lift_orbital (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (ψ : NontrivialAddChar F) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
      ∀ g₀ g'₀ : ↥d.lieZero → ℂ, d.IsLieScusp g₀ → Function.support g₀ ⊆ ω →
        IsTestFn g'₀ → Function.support g'₀ ⊆ ω →
        ∃ (f₀ f'₀ : ↥d.G → ℂ) (c : ℝ), 0 < c ∧
          f₀ ∈ testFunctions ↥d.G ∧ f'₀ ∈ testFunctions ↥d.G ∧
          (∀ (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV), d.IsProperFlagPair FW FV →
            ∀ p ∈ d.whittB FW FV,
              ∫ u : ↥(d.whittU FW FV), f₀ (p * u) ∂Measure.haar = 0) ∧
          ∀ x : ↥d.G,
            ∫ g : ↥d.G, f₀ (x⁻¹ * g * x) * f'₀ g ∂Measure.haar =
              (c : ℂ) * ∫ X : ↥d.lieZero, g₀ (d.adLie0 x⁻¹ X) * g'₀ X ∂d.measLie0 ψ := by
  haveI := t2Space_of_moduleTopology F d.ambient
  haveI := isTopologicalAddGroup_lieSubalgebra d.lieZero
  haveI := isModuleTopology_lieSubalgebra (F := F) d.lieZero
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology d.lieZero
  haveI := d.isAddHaarMeasure_measLie0 ψ
  obtain ⟨ω₁, hω₁, hopen⟩ := d.exists_nhds_isOpenEmbedding_AG_mul_exp
  obtain ⟨ω₂, hω₂, hpar⟩ := d.exists_nhds_mem_liePar_of_mul_AG_of_conj hW hV
  obtain ⟨ω₃, hω₃, hhaar⟩ := d.exists_nhds_haar_restrict_AG_mul_exp_eq ψ
  refine ⟨ω₁ ∩ ω₂ ∩ ω₃, inter_mem (inter_mem hω₁ hω₂) hω₃,
    fun ω Ω₀ hω hsmall g₀ g'₀ hg₀ hsupp hg'₀ hsupp' => ?_⟩
  obtain ⟨e, he⟩ := hω.exp_homeo
  have hΨopen := hopen ω Ω₀ hω (hsmall.of_inter_left _ |>.of_inter_left _) e he
  obtain ⟨c₀, hc₀0, hc₀top, hmeas⟩ :=
    hhaar ω Ω₀ hω (hsmall.of_inter_right _) e he (Measure.haar : Measure ↥d.AG)
  have hωm : MeasurableSet ω := hω.isOpen.measurableSet
  haveI : SigmaFinite ((d.measLie0 ψ).comap (Subtype.val : ↥ω → ↥d.lieZero)) :=
    SigmaFinite.of_map _ measurable_subtypeVal.aemeasurable
      (by rw [map_comap_subtypeVal hωm]; infer_instance)
  -- Compact open subgroup `K = A_G(F) ∩ ker H_G` of `A_G(F)`.
  set K : Set ↥d.AG := (d.hcA.ker : Set ↥d.AG) with hKdef
  have hKc : IsCompact K := d.isCompact_ker_hcA
  have hKo : IsOpen K := d.isOpen_ker_hcA
  have hKcl : IsClosed K := hKc.isClosed
  set α : ↥d.AG → ℂ := K.indicator (fun _ => (1 : ℂ)) with hαdef
  have hα : IsLocallyConstant α := by
    rw [IsLocallyConstant.iff_exists_open]
    intro a
    by_cases ha : a ∈ K
    · exact ⟨K, hKo, ha, fun b hb => by simp [hαdef, ha, hb]⟩
    · exact ⟨Kᶜ, hKcl.isOpen_compl, ha, fun b hb => by
        have hb' : b ∉ K := hb
        simp [hαdef, ha, hb']⟩
  have hpar' : ∀ (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) (a : ↥d.AG) (X : ↥ω),
      (a : ↥d.G) * ((e X : ↥Ω₀) : ↥d.G) ∈ d.parabolicP FW FV →
      ((X : ↥d.lieZero) : d.ambient) ∈ d.liePar FW FV := by
    intro FW FV a X hP
    obtain ⟨g₀', Y, hY, hXY⟩ := (hsmall.of_inter_left _ |>.of_inter_right _) X.val X.property
    have h1 := hpar g₀' Y hY (hXY ▸ X.val.property) a a.property (e X : ↥d.G)
      (hXY ▸ he X) FW FV hP
    rwa [← hXY] at h1
  set Ψ : ↥d.AG × ↥ω → ↥d.G := fun p => (p.1 : ↥d.G) * ((e p.2 : ↥Ω₀) : ↥d.G) with hΨdef
  have hmemTF : ∀ {h : ↥d.lieZero → ℂ}, IsTestFn h → Function.support h ⊆ ω →
      d.liftGroupWith e α h ∈ testFunctions ↥d.G := by
    intro h hh hhs
    refine ⟨d.isLocallyConstant_liftGroupWith hω e hΨopen hα hh.1, ?_⟩
    set S : Set ↥ω := Subtype.val ⁻¹' tsupport h
    have hSc : IsCompact S := by
      have hsub : tsupport h ⊆ ω := closure_minimal hhs hω.isClosed
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, Set.inter_eq_right.2 hsub]
      exact hh.2
    refine HasCompactSupport.intro ((hKc.prod hSc).image hΨopen.continuous) fun x hx => ?_
    by_contra hne
    have hxΩ := d.support_liftGroupWith_subset e α h hne
    rw [← d.range_mul_homeomorph_eq_AG_mul e] at hxΩ
    obtain ⟨⟨a, X⟩, rfl⟩ := hxΩ
    rw [d.liftGroupWith_mul e hΨopen.injective α h a X] at hne
    have haK : a ∈ K := by
      by_contra ha
      exact hne (by simp [hαdef, ha])
    have hhX : h X.val ≠ 0 := right_ne_zero_of_mul hne
    exact hx ⟨(a, X), ⟨haK, subset_tsupport h hhX⟩, rfl⟩
  set f₀ := d.liftGroupWith e α g₀ with hf₀def
  set f'₀ := d.liftGroupWith e α g'₀ with hf'₀def
  have hcpos : 0 < c₀.toReal * (Measure.haar : Measure ↥d.AG).real K := by
    have h1 : 0 < c₀.toReal := ENNReal.toReal_pos hc₀0 hc₀top
    have h2 : 0 < (Measure.haar : Measure ↥d.AG).real K := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (hKo.measure_ne_zero _ ⟨1, d.hcA.ker.one_mem⟩) hKc.measure_ne_top
    exact mul_pos h1 h2
  refine ⟨f₀, f'₀, c₀.toReal * (Measure.haar : Measure ↥d.AG).real K, hcpos,
    hmemTF hg₀.1 hsupp, hmemTF hg'₀ hsupp',
    fun FW FV hP p hp =>
      (d.isStronglyCuspidal_liftGroupWith hω e he hΨopen hpar' hα hg₀ FW FV hP p hp).2,
    fun x => ?_⟩
  -- Restrict the `G(F)`-integral to `A_G(F)·Ω₀` and change variables via `hmeas`.
  have hvan : ∀ g ∉ (d.AG : Set ↥d.G) * Ω₀, f₀ (x⁻¹ * g * x) * f'₀ g = 0 := fun g hg => by
    rw [hf'₀def, d.liftGroupWith_of_notMem e α g'₀ hg, mul_zero]
  have hΩm : MeasurableSet ((d.AG : Set ↥d.G) * Ω₀) := hω.isInvariantClopen.1.measurableSet
  have hrest : ∫ g : ↥d.G, f₀ (x⁻¹ * g * x) * f'₀ g ∂Measure.haar =
      ∫ g in (d.AG : Set ↥d.G) * Ω₀, f₀ (x⁻¹ * g * x) * f'₀ g ∂Measure.haar :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => hvan g hg).symm
  have hconj : ∀ (a : ↥d.AG) (X : ↥ω),
      x⁻¹ * Ψ (a, X) * x = Ψ (a, ⟨d.adLie0 x⁻¹ X.val, hω.adLie0_mem x⁻¹ X.val X.property⟩) := by
    intro a X
    have hac : x * (a : ↥d.G) = (a : ↥d.G) * x :=
      Subgroup.mem_center_iff.mp (d.AG_le_center a.property) x
    have hmul : x⁻¹ * ((a : ↥d.G) * ((e X : ↥Ω₀) : ↥d.G)) * x =
        (a : ↥d.G) * (x⁻¹ * ((e X : ↥Ω₀) : ↥d.G) * x) := by
      have ha1 : x⁻¹ * (a : ↥d.G) = (a : ↥d.G) * x⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hac, mul_inv_cancel_right]
      simp only [← mul_assoc, ha1]
    rw [hΨdef, hmul]
    congr 1
    apply Subtype.ext; apply Units.ext
    change (((x⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient) *
        ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) * ((x : d.ambientˣ) : d.ambient) =
      ((((e ⟨d.adLie0 x⁻¹ X.val, hω.adLie0_mem x⁻¹ X.val X.property⟩ : ↥Ω₀) : ↥d.G) :
        d.ambientˣ) : d.ambient)
    rw [he X, he ⟨d.adLie0 x⁻¹ X.val, _⟩, coe_adLie0, expA_conj_G d x⁻¹]
    simp only [Subgroup.coe_inv, inv_inv]
  rw [hrest, hmeas, integral_smul_measure]
  rw [hΨopen.measurableEmbedding.integral_map]
  have hprod : (fun p : ↥d.AG × ↥ω => f₀ (x⁻¹ * Ψ p * x) * f'₀ (Ψ p)) =
      fun p : ↥d.AG × ↥ω =>
        α p.1 * (g₀ (d.adLie0 x⁻¹ p.2.val) * g'₀ p.2.val) := by
    funext ⟨a, X⟩
    rw [hf₀def, hf'₀def, hconj a X, d.liftGroupWith_mul e hΨopen.injective α g₀ a _,
      d.liftGroupWith_mul e hΨopen.injective α g'₀ a X]
    have hαsq : α a * α a = α a := by
      by_cases ha : a ∈ K <;> simp [hαdef, ha]
    calc α a * g₀ (d.adLie0 x⁻¹ X.val) * (α a * g'₀ X.val)
        = (α a * α a) * (g₀ (d.adLie0 x⁻¹ X.val) * g'₀ X.val) := by ring
      _ = α a * (g₀ (d.adLie0 x⁻¹ X.val) * g'₀ X.val) := by rw [hαsq]
  rw [hprod, integral_prod_mul (f := α) (g := fun X : ↥ω => g₀ (d.adLie0 x⁻¹ X.val) * g'₀ X.val)]
  have hαint : ∫ a : ↥d.AG, α a ∂Measure.haar = ((Measure.haar : Measure ↥d.AG).real K : ℂ) := by
    rw [hαdef, integral_indicator_const (1 : ℂ) hKo.measurableSet, Complex.real_smul, mul_one]
  have hωint : ∫ X : ↥ω, g₀ (d.adLie0 x⁻¹ X.val) * g'₀ X.val
        ∂((d.measLie0 ψ).comap Subtype.val) =
      ∫ X : ↥d.lieZero, g₀ (d.adLie0 x⁻¹ X) * g'₀ X ∂d.measLie0 ψ := by
    have hmap := (MeasurableEmbedding.subtypeVal hωm).integral_map
      (μ := (d.measLie0 ψ).comap Subtype.val)
      (g := fun X : ↥d.lieZero => g₀ (d.adLie0 x⁻¹ X) * g'₀ X)
    rw [map_comap_subtypeVal hωm] at hmap
    rw [← hmap]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun X hX => by
      rw [Function.notMem_support.mp fun h => hX (hsupp' h), mul_zero]
  rw [hαint, hωint, Complex.real_smul]
  push_cast
  ring

end Specializations

end GGPData

end GSpinGGP
