/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.InvariantSets
import GSpinGGP.TraceFormula.DescentLocalSpan

/-!
# Elliptic semisimple elements

BP Astérisque 418, §1.1, p. 13: "a maximal torus `T` of `G` is said to be elliptic if `A_T = A_G`
[…] An element `x ∈ G(F)` will be said to be elliptic if it belongs to some elliptic maximal torus
(in particular it is semi-simple)."

* `GGPData.IsEllipticSS d x`: `x` is semisimple and commutes with an elliptic regular element.
* `GGPData.isEllipticSS_of_mem_closure`: the semisimple part of an element of the closure of the
  elliptic regular set is elliptic; `isEllipticSS_of_mem_closure_of_isSS` for a semisimple point and
  `isEllipticSS_diag_of_mem_closure` for `diag x`.
-/

open Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

section Def

variable {F : Type} [NontriviallyNormedField F] [LocalField F] (d : GGPData F)

/-- **`x ∈ G(F)` is elliptic** (BP Astérisque 418, §1.1, p. 13: `x` lies in an elliptic maximal
torus `T`, i.e. one with `A_T = A_G`): `x` is semisimple and commutes with an elliptic regular
element `y` (`ellipticRegularSet d.G d.lie d.AG`, i.e. `ellRegSet`).  This is BP's notion: for
`y` regular semisimple the centralizer `Z_G(y)` is the maximal torus `T_y` (Steinberg: the derived
group of `GSpin(W) × GSpin(V)` is simply connected), and `T_y` is elliptic exactly when
`Z_G(y)(F)/A_G(F)` is compact, i.e. when `y ∈ ellRegSet`; conversely an elliptic maximal torus `T`
contains a regular element of `T(F)` (the regular elements form a dense open subset of `T`, and
`T(F)` is dense in `T`), which is then elliptic regular and commutes with `x ∈ T(F)`. -/
def IsEllipticSS (x : ↥d.G) : Prop :=
  IsSS F ((x : d.ambientˣ) : d.ambient) ∧
    ∃ y ∈ ellipticRegularSet d.G d.lie d.AG, x * y = y * x

variable {d}

theorem IsEllipticSS.isSS {x : ↥d.G} (hx : d.IsEllipticSS x) :
    IsSS F ((x : d.ambientˣ) : d.ambient) := hx.1

end Def

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F)

/-- An elliptic regular element is elliptic. -/
theorem isEllipticSS_of_mem_ellRegSet {y : ↥d.G} (hy : y ∈ d.ellRegSet) : d.IsEllipticSS y :=
  ⟨(d.ellRegSet_subset_regularSet hy).1, y, hy, rfl⟩

/-- **Conjugates of `x e^N` lie in a neighbourhood of `x e^N` made of conjugates of `x z`**, `z`
commuting with `x`: for `x` semisimple and `N ∈ 𝔤_x` nilpotent, the `G`-domain
`Ω = (x exp ω)^{G(F)}` of a good neighbourhood `ω` of `0` in `𝔤_x(F)` (Waldspurger 2010, §3.1,
`waldspurger_goodNbhd`) is open and contains `g = x e^N`: for small `α ≠ 0`, `α² N ∈ ω` and
`α² N = h N h⁻¹` with `h` commuting with `x` (`kottwitz_nilpotent_sq_smul`), so
`h g h⁻¹ = x e^{α² N} ∈ Ω`.  (The argument of `exists_goodDomain_mem`.) -/
theorem exists_isOpen_mem_forall_eq_conj_mul {g x : ↥d.G}
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) {N : d.ambient}
    (hN : N ∈ lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) (hNnil : IsNilpotent N)
    (hgx : ((g : d.ambientˣ) : d.ambient) = ((x : d.ambientˣ) : d.ambient) * expA F N) :
    ∃ Ω : Set ↥d.G, IsOpen Ω ∧ g ∈ Ω ∧
      ∀ r ∈ Ω, ∃ k z : ↥d.G, z * x = x * z ∧ r = k * (x * z) * k⁻¹ := by
  have := isTopologicalRing_of_moduleTopology F d.ambient
  have : ContinuousSMul F d.ambient := IsModuleTopology.toContinuousSMul F d.ambient
  have hval : ∀ g h : ↥d.G, ((g : d.ambientˣ) : d.ambient) = ((h : d.ambientˣ) : d.ambient) →
      g = h := fun g h hgh => Subtype.ext (Units.ext hgh)
  set s : d.ambient := ((x : d.ambientˣ) : d.ambient) with hsd
  obtain ⟨ω, E, Ω, -, h0, hωo, -, -, -, hEc, -, -, ⟨e, he⟩, hΩo, -, hΩinv, hΩeq, -, -⟩ :=
    waldspurger_goodNbhd d x hx Filter.univ_mem
  obtain ⟨U, hUo, hUω⟩ := isOpen_induced_iff.1 hωo
  have hαN : ∀ α : F, α ^ 2 • N ∈ lieCentralizer d.lie s := fun α =>
    (lieCentralizer d.lie s).smul_mem _ hN
  have h0U : (0 : d.ambient) ∈ U := by
    have : (⟨0, (lieCentralizer d.lie s).zero_mem⟩ : ↥(lieCentralizer d.lie s)) ∈
        Subtype.val ⁻¹' U := by rw [hUω]; exact h0
    exact this
  have hf : Continuous fun α : F => α ^ 2 • N := (continuous_pow 2).smul continuous_const
  have hpre : (fun α : F => α ^ 2 • N) ⁻¹' U ∈ 𝓝 (0 : F) :=
    hf.continuousAt.preimage_mem_nhds (hUo.mem_nhds (by simpa using h0U))
  have := NormedField.nhdsNE_neBot (0 : F)
  obtain ⟨α, hαU, hα0⟩ : ∃ α : F, α ^ 2 • N ∈ U ∧ α ≠ 0 :=
    ((eventually_nhdsWithin_of_eventually_nhds (s := {0}ᶜ) hpre).and
      (self_mem_nhdsWithin (s := {0}ᶜ) (a := (0 : F)))).exists
  have hαω : α ^ 2 • N ∈ ω := by
    have : (⟨α ^ 2 • N, hαN α⟩ : ↥(lieCentralizer d.lie s)) ∈ Subtype.val ⁻¹' ω := by
      rw [← hUω]; exact hαU
    exact this
  obtain ⟨h, hhs, hhN⟩ := kottwitz_nilpotent_sq_smul d x hx hN hNnil hα0
  set X : ↥ω := ⟨α ^ 2 • N, hαω⟩
  have hcomm : ((h : d.ambientˣ) : d.ambient) * s = s * ((h : d.ambientˣ) : d.ambient) := by
    simpa using congrArg (fun g : ↥d.G => ((g : d.ambientˣ) : d.ambient)) hhs
  have hg' : h * g * h⁻¹ ∈ Ω := by
    rw [hΩeq]
    refine ⟨1, (e X : ↥d.G), (e X).property, hval _ _ ?_⟩
    rw [show (1 : ↥d.G) * (x * (e X : ↥d.G)) * 1⁻¹ = x * (e X : ↥d.G) by group]
    simp only [Subgroup.coe_mul, Units.val_mul]
    rw [he X]
    change ((h : d.ambientˣ) : d.ambient) * ((g : d.ambientˣ) : d.ambient) *
      ((h⁻¹ : ↥d.G) : d.ambientˣ) = s * expA F (α ^ 2 • N)
    rw [← hhN, expA_conj_G, hgx, ← mul_assoc, hcomm, mul_assoc, mul_assoc, mul_assoc]
    simp
  refine ⟨Ω, hΩo, ?_, fun r hr => ?_⟩
  · have := hΩinv h⁻¹ _ hg'
    rwa [show h⁻¹ * (h * g * h⁻¹) * h⁻¹⁻¹ = g by group] at this
  · rw [hΩeq] at hr
    obtain ⟨k, z, hz, rfl⟩ := hr
    exact ⟨k, z, hEc z hz, rfl⟩

/-- **The semisimple part of a point of the closure of the elliptic regular set is elliptic**
(BP Astérisque 418, §1.1, p. 13): if
`g = x e^N` is the Jordan decomposition of `g ∈ cl(G(F)_ell,reg)` (`x` semisimple, `N ∈ 𝔤_x`
nilpotent), then `x` is elliptic.  The open set of `exists_isOpen_mem_forall_eq_conj_mul` contains
`g`, hence an elliptic regular `y = k (x z) k⁻¹` with `z` commuting with `x`; then
`x z = k⁻¹ y k` is elliptic regular (`conj_mem_ellRegSet`) and commutes with `x`. -/
theorem isEllipticSS_of_mem_closure {g x : ↥d.G} (hg : g ∈ closure d.ellRegSet)
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) {N : d.ambient}
    (hN : N ∈ lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) (hNnil : IsNilpotent N)
    (hgx : ((g : d.ambientˣ) : d.ambient) = ((x : d.ambientˣ) : d.ambient) * expA F N) :
    d.IsEllipticSS x := by
  obtain ⟨Ω, hΩo, hgΩ, hΩ⟩ := d.exists_isOpen_mem_forall_eq_conj_mul hx hN hNnil hgx
  obtain ⟨y, hyΩ, hy⟩ := mem_closure_iff.1 hg Ω hΩo hgΩ
  obtain ⟨k, z, hzx, rfl⟩ := hΩ y hyΩ
  refine ⟨hx, x * z, ?_, by rw [mul_assoc, hzx]⟩
  have := conj_mem_ellRegSet d k⁻¹ hy
  rwa [show k⁻¹ * (k * (x * z) * k⁻¹) * k⁻¹⁻¹ = x * z by group] at this

/-- **A semisimple point of the closure of the elliptic regular set is elliptic.** The invariant
open set `Ω ∋ x` of `exists_isInvariantClopen_forall_eq_AG_mul_conj_mul_expA` (Waldspurger 2010,
§3.1) meets `ellRegSet` in some `y = a k (x z) k⁻¹`, `a ∈ A_G(F)`, `z` commuting with `x`; then
`x z = k⁻¹ (a⁻¹ y) k` is elliptic regular (`mul_mem_ellRegSet_of_mem_AG`, `conj_mem_ellRegSet`). -/
theorem isEllipticSS_of_mem_closure_of_isSS {x : ↥d.G} (hg : x ∈ closure d.ellRegSet)
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) : d.IsEllipticSS x := by
  obtain ⟨Ω, hΩ, hxΩ, hΩeq⟩ :=
    exists_isInvariantClopen_forall_eq_AG_mul_conj_mul_expA d x hx Filter.univ_mem
  obtain ⟨y, hyΩ, hy⟩ := mem_closure_iff.1 hg Ω hΩ.1 hxΩ
  obtain ⟨a, ha, k, z, hzx, rfl, -⟩ := hΩeq y hyΩ
  refine ⟨hx, x * z, ?_, by rw [mul_assoc, hzx]⟩
  have h1 := mul_mem_ellRegSet_of_mem_AG d ⟨a, ha⟩⁻¹ hy
  have h2 := conj_mem_ellRegSet d k⁻¹ h1
  rwa [show k⁻¹ * (((⟨a, ha⟩⁻¹ : ↥d.AG) : ↥d.G) * (a * (k * (x * z) * k⁻¹))) * k⁻¹⁻¹ = x * z by
    simp only [InvMemClass.coe_inv]; group] at h2

/-- **`diag x` is elliptic** when it lies in the closure of the elliptic regular set, for `x`
semisimple (`isSS_diag_of_isSS`). -/
theorem isEllipticSS_diag_of_mem_closure {x : ↥(GSpin d.QW)}
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (h : d.diag x ∈ closure d.ellRegSet) : d.IsEllipticSS (d.diag x) :=
  d.isEllipticSS_of_mem_closure_of_isSS h (isSS_diag_of_isSS d hss)

end GGPData

end GSpinGGP
