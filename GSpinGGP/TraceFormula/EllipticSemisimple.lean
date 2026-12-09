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
`T(F)` is dense in `T`), which is then elliptic regular and commutes with `x ∈ T(F)`.
This equivalence with BP's definition is background that is not formalized here. -/
def IsEllipticSS (x : ↥d.G) : Prop :=
  IsSS F ((x : d.ambientˣ) : d.ambient) ∧
    ∃ y ∈ ellipticRegularSet d.G d.lie d.AG, x * y = y * x

variable {d}

theorem IsEllipticSS.isSS {x : ↥d.G} (hx : d.IsEllipticSS x) :
    IsSS F ((x : d.ambientˣ) : d.ambient) := hx.1

/-- An elliptic regular element is elliptic. -/
theorem isEllipticSS_of_mem_ellipticRegularSet {y : ↥d.G}
    (hy : y ∈ ellipticRegularSet d.G d.lie d.AG) : d.IsEllipticSS y :=
  ⟨hy.1.1, y, hy, rfl⟩

end Def

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F)

/-- An elliptic regular element is elliptic. -/
theorem isEllipticSS_of_mem_ellRegSet {y : ↥d.G} (hy : y ∈ d.ellRegSet) : d.IsEllipticSS y :=
  isEllipticSS_of_mem_ellipticRegularSet hy

/-- **Conjugates of `x e^N` lie in a neighbourhood of `x e^N` made of conjugates of `x z`**, `z`
commuting with `x`: for `x` semisimple and `N ∈ 𝔤_x` nilpotent, the `G`-domain
`Ω = (x exp ω)^{G(F)}` of a good neighbourhood `ω` of `0` in `𝔤_x(F)` (Waldspurger 2010, §3.1,
`waldspurger_goodNbhd`) is open and contains `g = x e^N`: for small `α ≠ 0`, `α² N ∈ ω` and
`α² N = h N h⁻¹` with `h` commuting with `x` (`kottwitz_nilpotent_sq_smul`), so
`h g h⁻¹ = x e^{α² N} ∈ Ω` (`exists_goodDomain_mem_of_eq_mul_expA`). -/
theorem exists_isOpen_mem_forall_eq_conj_mul {g x : ↥d.G}
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) {N : d.ambient}
    (hN : N ∈ lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) (hNnil : IsNilpotent N)
    (hgx : ((g : d.ambientˣ) : d.ambient) = ((x : d.ambientˣ) : d.ambient) * expA F N) :
    ∃ Ω : Set ↥d.G, IsOpen Ω ∧ g ∈ Ω ∧
      ∀ r ∈ Ω, ∃ k z : ↥d.G, z * x = x * z ∧ r = k * (x * z) * k⁻¹ := by
  obtain ⟨Ω, hΩo, -, -, -, hΩeq, hg⟩ :=
    exists_goodDomain_mem_of_eq_mul_expA d hx hN hNnil hgx
  exact ⟨Ω, hΩo, hg, hΩeq⟩

/-- **The semisimple part of a point of the closure of the elliptic regular set is elliptic**
(BP Astérisque 418, §1.7, pp. 31–32, where the set of elliptic conjugacy classes is closed; the
definition of elliptic is §1.1, p. 13): if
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
