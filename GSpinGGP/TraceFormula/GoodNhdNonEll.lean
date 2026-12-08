/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.SemisimpleTaylor
import GSpinGGP.Foundations.HypPairEigen
import GSpinGGP.Foundations.HypPlane
import GSpinGGP.TraceFormula.DescentLocalSpan
import GSpinGGP.TraceFormula.FixCentralizerProduct
import GSpinGGP.TraceFormula.Lie
import GSpinGGP.GGP.Steinberg

/-!
# Good neighbourhoods away from `A_G(F)`: the non-elliptic cases

Preparations for the local form of Thesis Prop 12.3.1 (BP Astérisque 418, Prop 11.6.1) at a point
`c ∈ G(F)` that is not near-central, with Jordan decomposition `c = s e^N` (`s` semisimple, `N`
nilpotent in `𝔤_s`, `exists_eq_mul_expA_nilpotent`).

* §1 **Jordan contraction.** `s` is a limit of conjugates of `c` (`kottwitz_nilpotent_sq_smul`), so
  an open invariant set containing `s` contains `c` (`mem_of_semisimplePart_mem`) and a closed
  invariant set containing `c` contains `s` (`semisimplePart_mem_of_mem`).  Hence `c` is
  near-central iff `s ∈ A_G(F)` (`isNearCentral_iff_semisimplePart_mem_AG`); the direction `⇒`
  uses that a semisimple element of `SO(V)` with conjugates arbitrarily close to `1` is `1`
  (a Taylor argument at the simple root `1` of its minimal polynomial,
  `eventually_eq_one_of_frequently`).  If `V` is a hyperbolic plane every point is near-central
  (`isNearCentral_of_isHypPlane_QV`).
* §2 **Non-elliptic points.** If `s` is not in the closure of `G_ell,reg(F)`, an invariant clopen
  neighbourhood of `s` contains no elliptic regular element
  (`exists_invariantClopen_disjoint_ellRegSet`).
* §3 **Hyperbolic eigenplanes obstruct ellipticity.** If `P(s)` has a hyperbolic pair of
  eigenvectors `f, f'` in `W` (or in `V`), on a side that is not itself a hyperbolic plane, and
  every element commuting with `s` preserves the plane `⟨f, f'⟩`, then `s` is not in the closure of
  `G_ell,reg(F)` (`not_mem_closure_ellRegSet_of_hypPair_W`, `_V`): every `s z` near `s` with `z`
  commuting with `s` is centralized by the split torus `t ↦ (h(t), 1)` (`hypGSpin`, scaling `f`
  by `t⁻¹`), which is unbounded modulo `A_G(F)`.
* §4 **The descended datum at an elliptic point has no hyperbolic plane.** For `x ∈ GSpin(W)(F)`
  semisimple with `diag x` in the closure of `G_ell,reg(F)`, neither `W'_x = ker(P(x) − 1)` nor
  `V'_x = W'_x ⊕ Z` is a hyperbolic plane, i.e. the GGP datum `restrictFix x` has no
  hyperbolic-plane factor (`not_isHypPlane_restrictFix_QW_of_mem_closure_ellRegSet`, `_QV`).

The file binds `[PAdicField F]` because the `G`-domains it uses (`waldspurger_goodNbhd`, through
`exists_isOpen_forall_eq_conj_mul_expA`) are stated for `p`-adic `F`.
-/

noncomputable section

open Topology Filter

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (d : GGPData F)

/-! ## 1. Jordan contraction -/

section Jordan

/-- **The semisimple part `s` of `c = s e^N` is a limit of conjugates of `c`**: for `α → 0`,
`α²N = h N h⁻¹` with `h` commuting with `s` (`kottwitz_nilpotent_sq_smul`), so
`h c h⁻¹ = s e^{α²N} → s`. -/
theorem exists_conj_mem_of_semisimplePart {c s : ↥d.G}
    (hs : IsSS F ((s : d.ambientˣ) : d.ambient)) {N : d.ambient}
    (hN : N ∈ lieCentralizer d.lie ((s : d.ambientˣ) : d.ambient)) (hNil : IsNilpotent N)
    (hc : ((c : d.ambientˣ) : d.ambient) = ((s : d.ambientˣ) : d.ambient) * expA F N)
    {U : Set ↥d.G} (hU : U ∈ 𝓝 s) : ∃ h : ↥d.G, h * c * h⁻¹ ∈ U := by
  have := isTopologicalRing_of_moduleTopology F d.ambient
  have : ContinuousSMul F d.ambient := IsModuleTopology.toContinuousSMul F d.ambient
  have hev := eventually_mul_expA_mem (F := F) hU
  have hf : Tendsto (fun α : F => α ^ 2 • N) (𝓝 0) (𝓝 0) := by
    have : Continuous fun α : F => α ^ 2 • N := (continuous_pow 2).smul continuous_const
    simpa using this.tendsto 0
  have hpre := hf.eventually hev
  have := NormedField.nhdsNE_neBot (0 : F)
  obtain ⟨α, hαU, hα0⟩ : ∃ α : F, (∀ y : ↥d.G, ((y : d.ambientˣ) : d.ambient) =
      ((s : d.ambientˣ) : d.ambient) * expA F (α ^ 2 • N) → y ∈ U) ∧ α ≠ 0 :=
    ((eventually_nhdsWithin_of_eventually_nhds (s := {0}ᶜ) hpre).and
      (self_mem_nhdsWithin (s := {0}ᶜ) (a := (0 : F)))).exists
  obtain ⟨h, hhs, hhN⟩ := kottwitz_nilpotent_sq_smul d s hs hN hNil hα0
  refine ⟨h, hαU _ ?_⟩
  have hcomm : ((h : d.ambientˣ) : d.ambient) * ((s : d.ambientˣ) : d.ambient) =
      ((s : d.ambientˣ) : d.ambient) * ((h : d.ambientˣ) : d.ambient) := by
    simpa using congrArg (fun g : ↥d.G => ((g : d.ambientˣ) : d.ambient)) hhs
  change ((h : d.ambientˣ) : d.ambient) * ((c : d.ambientˣ) : d.ambient) *
    ((h⁻¹ : ↥d.G) : d.ambientˣ) = _
  rw [← hhN, expA_conj_G, hc, ← mul_assoc, hcomm, mul_assoc, mul_assoc, mul_assoc]
  simp

/-- An open invariant set containing the semisimple part `s` of `c` contains `c`. -/
theorem mem_of_semisimplePart_mem {Ω : Set ↥d.G} (hΩo : IsOpen Ω)
    (hΩinv : ∀ x g : ↥d.G, g ∈ Ω → x * g * x⁻¹ ∈ Ω) {c s : ↥d.G}
    (hs : IsSS F ((s : d.ambientˣ) : d.ambient)) {N : d.ambient}
    (hN : N ∈ lieCentralizer d.lie ((s : d.ambientˣ) : d.ambient)) (hNil : IsNilpotent N)
    (hc : ((c : d.ambientˣ) : d.ambient) = ((s : d.ambientˣ) : d.ambient) * expA F N)
    (hsΩ : s ∈ Ω) : c ∈ Ω := by
  obtain ⟨h, hh⟩ := exists_conj_mem_of_semisimplePart d hs hN hNil hc (hΩo.mem_nhds hsΩ)
  have := hΩinv h⁻¹ _ hh
  rwa [show h⁻¹ * (h * c * h⁻¹) * h⁻¹⁻¹ = c by group] at this

/-- A closed invariant set containing `c` contains its semisimple part `s`. -/
theorem semisimplePart_mem_of_mem {Ω : Set ↥d.G} (hΩc : IsClosed Ω)
    (hΩinv : ∀ x g : ↥d.G, g ∈ Ω → x * g * x⁻¹ ∈ Ω) {c s : ↥d.G}
    (hs : IsSS F ((s : d.ambientˣ) : d.ambient)) {N : d.ambient}
    (hN : N ∈ lieCentralizer d.lie ((s : d.ambientˣ) : d.ambient)) (hNil : IsNilpotent N)
    (hc : ((c : d.ambientˣ) : d.ambient) = ((s : d.ambientˣ) : d.ambient) * expA F N)
    (hcΩ : c ∈ Ω) : s ∈ Ω := by
  refine hΩc.closure_subset (mem_closure_iff_nhds.2 fun U hU => ?_)
  obtain ⟨h, hh⟩ := exists_conj_mem_of_semisimplePart d hs hN hNil hc hU
  exact ⟨_, hh, hΩinv h c hcΩ⟩

/-- `c = s e^N` with `s ∈ A_G(F)` is near-central: `s⁻¹ c = e^N` is unipotent, a limit of
conjugates of `1` (`exists_conj_mem_of_semisimplePart` at `1`), and `s` is central. -/
theorem isNearCentral_of_semisimplePart_mem_AG {c s : ↥d.G} {N : d.ambient}
    (hN : N ∈ lieCentralizer d.lie ((s : d.ambientˣ) : d.ambient)) (hNil : IsNilpotent N)
    (hc : ((c : d.ambientˣ) : d.ambient) = ((s : d.ambientˣ) : d.ambient) * expA F N)
    (hsAG : s ∈ d.AG) : IsNearCentral d c := by
  intro U hU
  have hu : (((s⁻¹ * c : ↥d.G) : d.ambientˣ) : d.ambient) =
      (((1 : ↥d.G) : d.ambientˣ) : d.ambient) * expA F N := by
    simp only [Subgroup.coe_mul, Units.val_mul, hc, OneMemClass.coe_one, Units.val_one, one_mul]
    rw [← mul_assoc]
    simp
  have h1 : IsSS F (((1 : ↥d.G) : d.ambientˣ) : d.ambient) := by
    change Module.End.IsSemisimple (LinearMap.mulLeft F (((1 : ↥d.G) : d.ambientˣ) : d.ambient))
    simp only [OneMemClass.coe_one, Units.val_one, LinearMap.mulLeft_one]
    exact Module.End.isSemisimple_id
  have hN1 : N ∈ lieCentralizer d.lie (((1 : ↥d.G) : d.ambientˣ) : d.ambient) :=
    mem_lieCentralizer.mpr ⟨(mem_lieCentralizer.mp hN).1, by simp⟩
  obtain ⟨h, hh⟩ := exists_conj_mem_of_semisimplePart d h1 hN1 hNil hu hU
  refine ⟨⟨s, hsAG⟩, h, ?_⟩
  have hcs : h * s⁻¹ = s⁻¹ * h :=
    (Subgroup.mem_center_iff.mp (d.AG_le_center (d.AG.inv_mem hsAG))) h
  have e : s⁻¹ * (h * c * h⁻¹) = h * (s⁻¹ * c) * h⁻¹ := by
    calc s⁻¹ * (h * c * h⁻¹) = (s⁻¹ * h) * c * h⁻¹ := by group
      _ = (h * s⁻¹) * c * h⁻¹ := by rw [hcs]
      _ = h * (s⁻¹ * c) * h⁻¹ := by group
  change s⁻¹ * (h * c * h⁻¹) ∈ U
  rw [e]; exact hh

/-- `P(g)` as an element of the endomorphism algebra, a unit with inverse `P(g⁻¹)`. -/
def specPUnit {U : Type*} [AddCommGroup U] [Module F U] (Q : QuadraticForm F U) (g : GSpin Q) :
    (Module.End F U)ˣ where
  val := (specP Q g : U →ₗ[F] U)
  inv := (specP Q g⁻¹ : U →ₗ[F] U)
  val_inv := by ext v; simp
  inv_val := by ext v; simp

theorem coe_specP_mul {U : Type*} [AddCommGroup U] [Module F U] (Q : QuadraticForm F U)
    (g h : GSpin Q) :
    ((specP Q (g * h) : U ≃ₗ[F] U) : Module.End F U) =
      (specP Q g : Module.End F U) * (specP Q h : Module.End F U) := by
  ext v; simp

/-- **A semisimple endomorphism with conjugates arbitrarily close to `1` is `1`**: its minimal
polynomial `q` is squarefree and kills those conjugates, so `q(1) = 0` and, by the Taylor
argument at the simple root `1` (`eventually_eq_one_of_frequently`), a conjugate close enough to
`1` is `1`. -/
theorem eq_one_of_isSemisimple_of_conj_near_one {U : Type*} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] {M : Module.End F U} (hM : M.IsSemisimple)
    (hnear : ∀ 𝒩 ∈ 𝓝 (1 : Module.End F U), ∃ u : (Module.End F U)ˣ,
      (u : Module.End F U) * M * ((u⁻¹ : (Module.End F U)ˣ) : Module.End F U) ∈ 𝒩) :
    M = 1 := by
  have : IsModuleTopology F (Module.End F U) := ⟨rfl⟩
  have : ContinuousSMul F (Module.End F U) := IsModuleTopology.toContinuousSMul F _
  set q := minpoly F M
  have hq : Squarefree q := hM.minpoly_squarefree
  have hconj : ∀ u : (Module.End F U)ˣ,
      Polynomial.aeval ((u : Module.End F U) * M * ((u⁻¹ : (Module.End F U)ˣ) : Module.End F U))
        q = 0 := fun u => by
    have := Polynomial.aeval_algHom_apply (conjAd F u).toAlgHom M q
    rw [minpoly.aeval, map_zero] at this
    exact this
  have hfreq : ∃ᶠ N in 𝓝 (1 : Module.End F U), Commute 1 N ∧ Polynomial.aeval (1 * N) q = 0 := by
    rw [Filter.frequently_iff]
    intro 𝒩 h𝒩
    obtain ⟨u, hu⟩ := hnear 𝒩 h𝒩
    exact ⟨_, hu, Commute.one_left _, by rw [one_mul]; exact hconj u⟩
  have hev := eventually_eq_one_of_frequently hq isUnit_one hfreq
  obtain ⟨u, hu⟩ := hnear _ hev
  have h1 := hu (Commute.one_left _) (by rw [one_mul]; exact hconj u)
  calc M = ((u⁻¹ : (Module.End F U)ˣ) : Module.End F U) *
        ((u : Module.End F U) * M * ((u⁻¹ : (Module.End F U)ˣ) : Module.End F U)) *
        (u : Module.End F U) := by simp [mul_assoc]
    _ = 1 := by rw [h1]; simp

/-- **One side of a near-central semisimple element**: if `π : G → GSpin(U)` is continuous, kills
`A_G(F)` under `P`, and `s` is semisimple with `1` in the closure of `A_G(F) s^{G(F)}`, then
`P(π s) = 1`. -/
theorem specP_eq_one_of_nearCentral_side {U : Type*} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] [TopologicalSpace U] [IsModuleTopology F U] {Q : QuadraticForm F U}
    (π : ↥d.G →* GSpin Q) (hπ : Continuous π) (hAG : ∀ a ∈ d.AG, specP Q (π a) = 1)
    {s : ↥d.G} (hs : IsSS F (((π s : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))
    (hnc : ∀ V ∈ 𝓝 (1 : ↥d.G), ∃ (a : ↥d.AG) (x : ↥d.G), ((a : ↥d.G))⁻¹ * (x * s * x⁻¹) ∈ V) :
    specP Q (π s) = 1 := by
  have : IsModuleTopology F (Module.End F U) := ⟨rfl⟩
  have hM : Module.End.IsSemisimple (specP Q (π s) : Module.End F U) :=
    isSemisimple_specP_of_isSS Q (π s) hs
  have hc : Continuous fun y : ↥d.G => ((specP Q (π y) : U ≃ₗ[F] U) : Module.End F U) :=
    continuous_specP_toEnd hπ
  have key := eq_one_of_isSemisimple_of_conj_near_one hM fun 𝒩 h𝒩 => by
    have hV : (fun y : ↥d.G => ((specP Q (π y) : U ≃ₗ[F] U) : Module.End F U)) ⁻¹' 𝒩 ∈
        𝓝 (1 : ↥d.G) := by
      have h1 : ((specP Q (π 1) : U ≃ₗ[F] U) : Module.End F U) = 1 := by
        rw [map_one, map_one]; rfl
      exact hc.continuousAt.preimage_mem_nhds (h1 ▸ h𝒩)
    obtain ⟨a, x, hax⟩ := hnc _ hV
    refine ⟨specPUnit Q (π x), ?_⟩
    have e : ((specP Q (π (((a : ↥d.G))⁻¹ * (x * s * x⁻¹))) : U ≃ₗ[F] U) : Module.End F U) =
        ((specPUnit Q (π x) : (Module.End F U)ˣ) : Module.End F U) *
          (specP Q (π s) : Module.End F U) *
          (((specPUnit Q (π x))⁻¹ : (Module.End F U)ˣ) : Module.End F U) := by
      rw [map_mul π, map_inv π, map_mul (specP Q), map_inv (specP Q), hAG a a.property, inv_one,
        one_mul, map_mul π, map_mul π, map_inv π, coe_specP_mul, coe_specP_mul]
      rfl
    rw [← e]; exact hax
  exact LinearEquiv.ext fun v => LinearMap.congr_fun key v

/-- **A near-central semisimple element lies in `A_G(F)`**: on each side that is not a
hyperbolic plane, `P` of the component is `1` (`specP_eq_one_of_nearCentral_side`), so the
component is a scalar (`ker_specP`). -/
theorem mem_AG_of_isSS_of_nearCentral {s : ↥d.G} (hs : IsSS F ((s : d.ambientˣ) : d.ambient))
    (hnc : ∀ V ∈ 𝓝 (1 : ↥d.G), ∃ (a : ↥d.AG) (x : ↥d.G), ((a : ↥d.G))⁻¹ * (x * s * x⁻¹) ∈ V) :
    s ∈ d.AG := by
  classical
  by_cases hV : IsHypPlane d.QV
  · rw [HypVAux.AG_eq_top hV]; trivial
  have hsW := isSS_algHom (AlgHom.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) hs
  have hsW' : IsSS F (((d.fst s : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    hsW
  have hsV := isSS_algHom (AlgHom.snd F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) hs
  have hsV' : IsSS F (((d.snd s : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) :=
    hsV
  have hV1 : specP d.QV (d.snd s) = 1 :=
    specP_eq_one_of_nearCentral_side d d.snd (d.continuous_snd)
      (fun a ha => congrArg Subtype.val (d.Pbar_snd_eq_one_of_mem_AG hV ha)) hsV' hnc
  have hVsc : d.snd s ∈ splitCentralGSpin d.QV := by
    rw [← MonoidHom.mem_ker, ker_specP d.nondeg_QV] at hV1
    obtain ⟨c, hc⟩ := hV1
    rw [← hc]; exact scalarGSpin_mem_splitCentralGSpin _ c
  have hWsc : d.fst s ∈ splitCentralGSpin d.QW := by
    by_cases hW : IsHypPlane d.QW
    · unfold splitCentralGSpin; simp [hW]
    · have hW1 : specP d.QW (d.fst s) = 1 :=
        specP_eq_one_of_nearCentral_side d d.fst (d.continuous_fst)
          (fun a ha => congrArg Subtype.val (d.Pbar_fst_eq_one_of_mem_AG hW ha)) hsW' hnc
      rw [← MonoidHom.mem_ker, ker_specP d.nondeg] at hW1
      obtain ⟨c, hc⟩ := hW1
      rw [← hc]; exact scalarGSpin_mem_splitCentralGSpin _ c
  exact ⟨(d.fst s, d.snd s), ⟨hWsc, hVsc⟩, d.pair_fst_snd s⟩

/-- **`c` is near-central iff its semisimple part lies in `A_G(F)`** (the equivalence stated in the
docstring of `IsNearCentral`). -/
theorem isNearCentral_iff_semisimplePart_mem_AG {c s : ↥d.G}
    (hs : IsSS F ((s : d.ambientˣ) : d.ambient)) {N : d.ambient}
    (hN : N ∈ lieCentralizer d.lie ((s : d.ambientˣ) : d.ambient)) (hNil : IsNilpotent N)
    (hc : ((c : d.ambientˣ) : d.ambient) = ((s : d.ambientˣ) : d.ambient) * expA F N) :
    IsNearCentral d c ↔ s ∈ d.AG := by
  refine ⟨fun hnc => mem_AG_of_isSS_of_nearCentral d hs fun V hV => ?_,
    isNearCentral_of_semisimplePart_mem_AG d hN hNil hc⟩
  obtain ⟨Ω, hΩ, hmem, hΩV⟩ := hc_exists_invariantClopen_nearCentral d hV
  exact hΩV s (semisimplePart_mem_of_mem d hΩ.2.1 hΩ.2.2.1 hs hN hNil hc (hmem c hnc))

/-- **Hyperbolic-plane case** (Thesis Prop. 12.3.1): if `V` is a hyperbolic plane then
`A_G(F) = G(F)` and every point is near-central. -/
theorem isNearCentral_of_isHypPlane_QV (hV : IsHypPlane d.QV) (c : ↥d.G) : IsNearCentral d c := by
  intro U hU
  refine ⟨⟨c, by rw [HypVAux.AG_eq_top hV]; trivial⟩, 1, ?_⟩
  simpa using mem_of_mem_nhds hU

end Jordan

/-! ## 2. Non-elliptic semisimple points -/

section NonEll

/-- **An invariant clopen neighbourhood avoiding the elliptic regular set** (non-elliptic case
of Thesis Prop. 12.3.1): a semisimple `s ∉ closure G(F)_{ell,reg}` lies in an invariant clopen
`Ω` disjoint from `G(F)_{ell,reg}`.  Take `ω₀` with `s e^{ω₀} ⊆ (closure G_{ell,reg})ᶜ`; every
point of the clopen set `Ω` of `exists_isInvariantClopen_forall_eq_AG_mul_conj_mul_expA` is
`a k (s z) k⁻¹` with `s z` non-elliptic, and `G_{ell,reg}` is stable under `A_G(F)` and
conjugation. -/
theorem exists_invariantClopen_disjoint_ellRegSet {s : ↥d.G}
    (hs : IsSS F ((s : d.ambientˣ) : d.ambient)) (hsell : s ∉ closure d.ellRegSet) :
    ∃ Ω, IsInvariantClopen d Ω ∧ s ∈ Ω ∧ ∀ g ∈ Ω, g ∉ d.ellRegSet := by
  have hU : (closure d.ellRegSet)ᶜ ∈ 𝓝 s := isClosed_closure.isOpen_compl.mem_nhds hsell
  obtain ⟨Ω, hΩ, hsΩ, hrep⟩ :=
    GGPData.exists_isInvariantClopen_forall_eq_AG_mul_conj_mul_expA d s hs
      (eventually_mul_expA_mem (F := F) hU)
  refine ⟨Ω, hΩ, hsΩ, fun r hr hrell => ?_⟩
  obtain ⟨a, ha, k, z, -, rfl, Y, hY, -, hz⟩ := hrep r hr
  have hsz : s * z ∈ (closure d.ellRegSet)ᶜ := hY (s * z) (by simp [hz])
  apply hsz
  apply subset_closure
  have h1 := mul_mem_ellRegSet_of_mem_AG d ⟨a, ha⟩⁻¹ hrell
  have h2 := conj_mem_ellRegSet d k⁻¹ h1
  have e : k⁻¹ * (((⟨a, ha⟩⁻¹ : ↥d.AG) : ↥d.G) * (a * (k * (s * z) * k⁻¹))) * k⁻¹⁻¹ = s * z := by
    simp only [InvMemClass.coe_inv]; group
  rwa [e] at h2

/-- **A centralizer containing an unbounded hyperbolic torus is not compact modulo `A_G(F)`**.
Let `π : G(F) → GSpin(U)` be continuous with `P ∘ π` trivial on `A_G(F)`, `ι` a section of `π`,
and `f, f'` a hyperbolic pair of `U`.  If `ι h(t)` (the torus `hypGSpin`, acting by `t⁻¹` on `f`)
centralizes `g` for all `t`, then `g` is not elliptic: `g ↦ ⟨P(π g) f, f'⟩` descends to a
continuous function on `G(F)/A_G(F)` which is unbounded on the image of the centralizer. -/
theorem not_mem_ellRegSet_of_hypGSpin_mem_centralizer {U : Type*} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] [TopologicalSpace U] [IsModuleTopology F U] {Q : QuadraticForm F U}
    (π : ↥d.G →* GSpin Q) (hπ : Continuous π) (ι : GSpin Q → ↥d.G) (hπι : ∀ y, π (ι y) = y)
    (hAG : ∀ a ∈ d.AG, specP Q (π a) = 1)
    {f f' : U} (hf : Q f = 0) (hf' : Q f' = 0) (hp : QuadraticMap.polar Q f f' = 1) {g : ↥d.G}
    (hg : ∀ t : Fˣ, ι (hypGSpin hf hf' hp t) ∈ Subgroup.centralizer ({g} : Set ↥d.G)) :
    g ∉ d.ellRegSet := by
  intro hgell
  have hK := hgell.2
  set φ₀ : ↥d.G → F := fun y => QuadraticMap.polar Q f' (specP Q (π y) f) with hφ₀
  have hφ₀c : Continuous φ₀ :=
    (IsModuleTopology.continuous_of_linearMap (QuadraticMap.polarBilin Q f')).comp
      (continuous_specP_apply hπ f)
  have hφ₀AG : ∀ y₁ y₂ : ↥d.G, y₁⁻¹ * y₂ ∈ d.AG → φ₀ y₁ = φ₀ y₂ := fun y₁ y₂ h => by
    have : y₂ = y₁ * (y₁⁻¹ * y₂) := by group
    simp only [hφ₀]
    rw [this, map_mul, map_mul, hAG _ h, mul_one]
  let φ : ↥d.G ⧸ d.AG → F := fun q =>
    Quotient.liftOn' q φ₀ fun y₁ y₂ h => hφ₀AG y₁ y₂ (QuotientGroup.leftRel_apply.mp h)
  have hφc : Continuous φ := hφ₀c.quotient_liftOn' _
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hφc.continuousOn
  obtain ⟨r, hr⟩ := NormedField.exists_lt_norm F C
  have hr0 : r ≠ 0 := by
    rintro rfl
    have h1 := hC _ ⟨1, Subgroup.one_mem _, rfl⟩
    rw [norm_zero] at hr
    linarith [norm_nonneg (φ (QuotientGroup.mk (1 : ↥d.G)))]
  set t : Fˣ := (Units.mk0 r hr0)⁻¹
  have hmem := hC _ ⟨_, hg t, rfl⟩
  have hval : φ (QuotientGroup.mk (ι (hypGSpin hf hf' hp t))) = r := by
    change φ₀ _ = r
    have hp' : QuadraticMap.polar Q f' f = 1 := by rw [QuadraticMap.polar_comm]; exact hp
    simp only [hφ₀, hπι, specP_hypGSpin, QuadraticMap.polar_self, hf, smul_zero, hp', one_smul]
    simp only [zero_smul, smul_zero, add_zero]
    rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, hp']
    simp [t]
  rw [hval] at hmem
  linarith

/-- **A hyperbolic plane of eigenvectors obstructs ellipticity** (generic form, for one factor
`π : G(F) → GSpin(U)` of `G`).  Let `s` be semisimple, `U₀ ≤ U` a plane with hyperbolic pair
`f, f'` that are eigenvectors of `P(π s)` (eigenvalues `μ, μ⁻¹`), and suppose every `z` commuting
with `s` preserves `U₀`.  Then `s ∉ closure G(F)_{ell,reg}`.

Points near `s` are conjugate to `s z` with `z` near `1` commuting with `s`
(`exists_isOpen_forall_eq_conj_mul_expA`).  Near `1`, `P(π z)` keeps `f, f'` off each other's
lines, so the isometry `P(π z)` of the hyperbolic plane `U₀` is diagonal on `f, f'`
(`exists_smul_of_isometry_of_not_mem_span`); then the torus `h(t)` of `(f, f')` commutes with
`π(s z)` (`commute_hypUnit`) and `s z` is not elliptic
(`not_mem_ellRegSet_of_hypGSpin_mem_centralizer`). -/
theorem not_mem_closure_ellRegSet_of_hypPair {U : Type*} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] [TopologicalSpace U] [IsModuleTopology F U] {Q : QuadraticForm F U}
    (π : ↥d.G →* GSpin Q) (hπ : Continuous π) (ι : GSpin Q → ↥d.G) (hπι : ∀ y, π (ι y) = y)
    (hι : ∀ (y : GSpin Q) (g : ↥d.G), y * π g = π g * y → ι y * g = g * ι y)
    (hAG : ∀ a ∈ d.AG, specP Q (π a) = 1)
    {s : ↥d.G} (hs : IsSS F ((s : d.ambientˣ) : d.ambient))
    {U₀ : Submodule F U} (hU₀ : Module.finrank F U₀ = 2) {f f' : U} (hfU : f ∈ U₀)
    (hf'U : f' ∈ U₀) (hf : Q f = 0) (hf' : Q f' = 0) (hp : QuadraticMap.polar Q f f' = 1)
    {μ : Fˣ} (hsf : specP Q (π s) f = (μ : F) • f)
    (hsf' : specP Q (π s) f' = ((μ⁻¹ : Fˣ) : F) • f')
    (hinv : ∀ z : ↥d.G, z * s = s * z → ∀ u ∈ U₀, specP Q (π z) u ∈ U₀) :
    s ∉ closure d.ellRegSet := by
  intro hsell
  have hp' : QuadraticMap.polar Q f' f = 1 := by rw [QuadraticMap.polar_comm]; exact hp
  -- `v ∈ F f'` has `⟨v, f'⟩ = 0`, and `v ∈ F f` has `⟨v, f⟩ = 0`.
  have hspan : ∀ {e v : U}, Q e = 0 → v ∈ F ∙ e → QuadraticMap.polar Q v e = 0 := by
    intro e v he hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_self, he, smul_zero, smul_zero]
  set O : Set ↥d.G := {z | QuadraticMap.polar Q (specP Q (π z) f) f' ≠ 0 ∧
    QuadraticMap.polar Q (specP Q (π z) f') f ≠ 0} with hOdef
  have hO : O ∈ 𝓝 (1 : ↥d.G) := by
    have c1 : Continuous fun z : ↥d.G => QuadraticMap.polar Q (specP Q (π z) f) f' :=
      (IsModuleTopology.continuous_of_linearMap ((QuadraticMap.polarBilin Q).flip f')).comp
        (continuous_specP_apply hπ f)
    have c2 : Continuous fun z : ↥d.G => QuadraticMap.polar Q (specP Q (π z) f') f :=
      (IsModuleTopology.continuous_of_linearMap ((QuadraticMap.polarBilin Q).flip f)).comp
        (continuous_specP_apply hπ f')
    refine ((isOpen_compl_singleton.preimage c1).inter
      (isOpen_compl_singleton.preimage c2)).mem_nhds ?_
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_singleton_iff, map_one,
      FunLike.coe_one_eq_id, id_eq, hp, hp']
    exact ⟨one_ne_zero, one_ne_zero⟩
  obtain ⟨Ω, hΩo, hsΩ, hrep⟩ :=
    GGPData.exists_isOpen_forall_eq_conj_mul_expA d s hs (eventually_mul_expA_mem (F := F) hO)
  obtain ⟨r, hrΩ, hrell⟩ := mem_closure_iff.mp hsell Ω hΩo hsΩ
  obtain ⟨k, z, hzs, rfl, Y, hY, -, hz⟩ := hrep r hrΩ
  have hzO : z ∈ O := hY z (by simp [hz])
  have hszell : s * z ∈ d.ellRegSet := by
    have h := conj_mem_ellRegSet d k⁻¹ hrell
    have e : k⁻¹ * (k * (s * z) * k⁻¹) * k⁻¹⁻¹ = s * z := by group
    rwa [e] at h
  obtain ⟨ν, hzf, hzf'⟩ := exists_smul_of_isometry_of_not_mem_span hU₀ hfU hf'U hf hf' hp
    (specP Q (π z) : U →ₗ[F] U) (specP_isometry (π z)) (hinv z hzs)
    (fun h => hzO.1 (hspan hf' h)) (fun h => hzO.2 (hspan hf h))
  have hgf : specP Q (π (s * z)) f = ((μ * ν : Fˣ) : F) • f := by
    rw [map_mul, map_mul, mul_apply_eq_comp]
    erw [hzf]
    rw [LinearEquiv.map_smul, hsf, smul_smul, Units.val_mul, mul_comm]
  have hgf' : specP Q (π (s * z)) f' = (((μ * ν)⁻¹ : Fˣ) : F) • f' := by
    rw [map_mul, map_mul, mul_apply_eq_comp]
    erw [hzf']
    rw [LinearEquiv.map_smul, hsf', smul_smul, mul_inv, Units.val_mul, mul_comm]
  refine not_mem_ellRegSet_of_hypGSpin_mem_centralizer d π hπ ι hπι hAG hf hf' hp
    (fun t => ?_) hszell
  rw [Subgroup.mem_centralizer_iff]
  rintro g rfl
  have hc := commute_hypUnit hf hf' hp hgf hgf' t
  have hy : hypGSpin hf hf' hp t * π (s * z) = π (s * z) * hypGSpin hf hf' hp t :=
    Subtype.ext (Units.ext hc.eq.symm)
  exact (hι _ _ hy).symm

/-- An element commuting with `x` preserves the fixed space `ker(P(x) − 1)`. -/
theorem specP_mem_fixedSub_of_commute {U : Type*} [AddCommGroup U] [Module F U]
    {Q : QuadraticForm F U} {x y : GSpin Q} (hxy : y * x = x * y) {u : U}
    (hu : u ∈ fixedSub x) : specP Q y u ∈ fixedSub x := by
  simp only [fixedSub, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero] at hu ⊢
  change specP Q x (specP Q y u) = specP Q y u
  rw [← mul_apply_eq_comp, ← map_mul, ← hxy, map_mul, mul_apply_eq_comp]
  rw [show specP Q x u = u from hu]

/-- **`W`-side instance of `not_mem_closure_ellRegSet_of_hypPair`** (`π = fst`, section
`y ↦ (y, 1)`; needs `W` not a hyperbolic plane, so that `A_G(F)` acts trivially through `P_W`). -/
theorem not_mem_closure_ellRegSet_of_hypPair_W (hW : ¬ IsHypPlane d.QW) {s : ↥d.G}
    (hs : IsSS F ((s : d.ambientˣ) : d.ambient)) {U₀ : Submodule F (Fin d.m → F)}
    (hU₀ : Module.finrank F U₀ = 2) {f f' : Fin d.m → F} (hfU : f ∈ U₀) (hf'U : f' ∈ U₀)
    (hf : d.QW f = 0) (hf' : d.QW f' = 0) (hp : QuadraticMap.polar d.QW f f' = 1) {μ : Fˣ}
    (hsf : specP d.QW (d.fst s) f = (μ : F) • f)
    (hsf' : specP d.QW (d.fst s) f' = ((μ⁻¹ : Fˣ) : F) • f')
    (hinv : ∀ z : ↥d.G, z * s = s * z → ∀ u ∈ U₀, specP d.QW (d.fst z) u ∈ U₀) :
    s ∉ closure d.ellRegSet :=
  not_mem_closure_ellRegSet_of_hypPair d d.fst d.continuous_fst (fun y => d.pair (y, 1))
    (fun _ => rfl)
    (fun y g h => d.G_ext (by rw [map_mul, map_mul]; exact h)
      (by rw [map_mul, map_mul]; change 1 * d.snd g = d.snd g * 1; rw [one_mul, mul_one]))
    (fun a ha => congrArg Subtype.val (d.Pbar_fst_eq_one_of_mem_AG hW ha)) hs hU₀ hfU hf'U hf hf'
    hp hsf hsf' hinv

/-- **`V`-side instance of `not_mem_closure_ellRegSet_of_hypPair`** (`π = snd`, section
`y ↦ (1, y)`; needs `V` not a hyperbolic plane). -/
theorem not_mem_closure_ellRegSet_of_hypPair_V (hV : ¬ IsHypPlane d.QV) {s : ↥d.G}
    (hs : IsSS F ((s : d.ambientˣ) : d.ambient)) {U₀ : Submodule F d.V}
    (hU₀ : Module.finrank F U₀ = 2) {f f' : d.V} (hfU : f ∈ U₀) (hf'U : f' ∈ U₀)
    (hf : d.QV f = 0) (hf' : d.QV f' = 0) (hp : QuadraticMap.polar d.QV f f' = 1) {μ : Fˣ}
    (hsf : specP d.QV (d.snd s) f = (μ : F) • f)
    (hsf' : specP d.QV (d.snd s) f' = ((μ⁻¹ : Fˣ) : F) • f')
    (hinv : ∀ z : ↥d.G, z * s = s * z → ∀ u ∈ U₀, specP d.QV (d.snd z) u ∈ U₀) :
    s ∉ closure d.ellRegSet :=
  not_mem_closure_ellRegSet_of_hypPair d d.snd d.continuous_snd d.inr (fun _ => rfl)
    (fun y g h => d.G_ext
      (by rw [map_mul, map_mul]; change 1 * d.fst g = d.fst g * 1; rw [one_mul, mul_one])
      (by rw [map_mul, map_mul]; exact h))
    (fun a ha => congrArg Subtype.val (d.Pbar_snd_eq_one_of_mem_AG hV ha)) hs hU₀ hfU hf'U hf hf'
    hp hsf hsf' hinv

/-- **Case 2 entry, `W'_x`** (Thesis Prop. 12.3.1): if `W` is not a hyperbolic plane and
`diag x ∈ closure G(F)_{ell,reg}` for semisimple `x`, then `W'_x = ker(P(x) − 1)` is not a
hyperbolic plane: otherwise a hyperbolic pair of `W'_x` is fixed by `P(x)`, and every element
commuting with `diag x` preserves `W'_x`, so `not_mem_closure_ellRegSet_of_hypPair_W` applies. -/
theorem not_isHypPlane_restrictFix_QW_of_mem_closure_ellRegSet (hW : ¬ IsHypPlane d.QW)
    {x : ↥(GSpin d.QW)} (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)) (hell : d.diag x ∈ closure d.ellRegSet) :
    ¬ IsHypPlane (d.restrictFix x hx).QW := by
  intro hhyp
  obtain ⟨e, e', he, he', hp⟩ := exists_hypPair_of_isHypPlane hhyp
  have hU₀ : Module.finrank F (fixedSub x) = 2 := by
    have := hhyp.1
    simpa [Module.finrank_fin_fun] using this
  have hfix : ∀ w, specP d.QW x (d.fixIsoW x w) = d.fixIsoW x w := fun w => by
    have h := d.fixIsoW_mem x w
    simp only [fixedSub, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      sub_eq_zero] at h
    exact h
  refine not_mem_closure_ellRegSet_of_hypPair_W d hW (isSS_diag_of_isSS d hxss) hU₀
    (d.fixIsoW_mem x e) (d.fixIsoW_mem x e') ((d.fixIsoW x).map_app e ▸ he)
    ((d.fixIsoW x).map_app e' ▸ he') (μ := 1) ?_ ?_ ?_ ?_ hell
  · rw [QuadraticMap.polar, ← map_add, (d.fixIsoW x).map_app, (d.fixIsoW x).map_app,
      (d.fixIsoW x).map_app]
    exact hp
  · rw [Units.val_one, one_smul]; exact hfix e
  · rw [inv_one, Units.val_one, one_smul]; exact hfix e'
  · intro z hz u hu
    have h := congrArg d.fst hz
    rw [map_mul, map_mul] at h
    exact specP_mem_fixedSub_of_commute h hu

/-- **Case 2 entry, `V'_x`** (Thesis Prop. 12.3.1): if `V` is not a hyperbolic plane and
`diag x ∈ closure G(F)_{ell,reg}` for semisimple `x`, then `V'_x = W'_x ⊕ Z = ker(P(x) − 1)` on
`V` is not a hyperbolic plane (as for `W'_x`, with `not_mem_closure_ellRegSet_of_hypPair_V`). -/
theorem not_isHypPlane_restrictFix_QV_of_mem_closure_ellRegSet (hV : ¬ IsHypPlane d.QV)
    {x : ↥(GSpin d.QW)} (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)) (hell : d.diag x ∈ closure d.ellRegSet) :
    ¬ IsHypPlane (d.restrictFix x hx).QV := by
  intro hhyp
  obtain ⟨e, e', he, he', hp⟩ := exists_hypPair_of_isHypPlane hhyp
  have hU₀ : Module.finrank F (fixedSub (d.incl x)) = 2 := by
    rw [← (d.QVfixIso x).toLinearEquiv.finrank_eq, Module.finrank_prod]
    have := hhyp.1
    rw [Module.finrank_prod, Module.finrank_fin_fun] at this
    exact this
  have hmem : ∀ v, d.fixIsoV hx v ∈ fixedSub (d.incl x) := fun v => by
    rw [GGPData.fixIsoV_apply]
    exact (d.mem_fixedSub_incl_iff x _ _).mpr (d.fixIsoW_mem x v.1)
  have hfix : ∀ v, specP d.QV (d.incl x) (d.fixIsoV hx v) = d.fixIsoV hx v := fun v => by
    have h := hmem v
    simp only [fixedSub, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      sub_eq_zero] at h
    exact h
  refine not_mem_closure_ellRegSet_of_hypPair_V d hV (isSS_diag_of_isSS d hxss) hU₀
    (hmem e) (hmem e') ((d.fixIsoV hx).map_app e ▸ he)
    ((d.fixIsoV hx).map_app e' ▸ he') (μ := 1) ?_ ?_ ?_ ?_ hell
  · rw [QuadraticMap.polar, ← map_add, (d.fixIsoV hx).map_app, (d.fixIsoV hx).map_app,
      (d.fixIsoV hx).map_app]
    exact hp
  · rw [Units.val_one, one_smul]; exact hfix e
  · rw [inv_one, Units.val_one, one_smul]; exact hfix e'
  · intro z hz u hu
    have h := congrArg d.snd hz
    rw [map_mul, map_mul] at h
    exact specP_mem_fixedSub_of_commute h hu

/-- **Case 2 entry** (Thesis Prop. 12.3.1): for `W`, `V` not hyperbolic planes and semisimple `x`
with `diag x ∈ closure G(F)_{ell,reg}`, neither space of the descended datum
`(W'_x, V'_x)` is a hyperbolic plane. -/
theorem not_isHypPlane_restrictFix_of_mem_closure_ellRegSet (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) {x : ↥(GSpin d.QW)}
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : d.diag x ∈ closure d.ellRegSet) :
    ¬ IsHypPlane (d.restrictFix x (isNondeg_fixedSub_of_isSS d.nondeg x hxss)).QW ∧
      ¬ IsHypPlane (d.restrictFix x (isNondeg_fixedSub_of_isSS d.nondeg x hxss)).QV :=
  ⟨not_isHypPlane_restrictFix_QW_of_mem_closure_ellRegSet d hW hxss _ hell,
    not_isHypPlane_restrictFix_QV_of_mem_closure_ellRegSet d hV hxss _ hell⟩

end NonEll

end GSpinGGP
