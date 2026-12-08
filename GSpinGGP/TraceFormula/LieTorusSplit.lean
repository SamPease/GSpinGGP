/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LuoTorusHyps
import GSpinGGP.TraceFormula.OrbitSpecUnique
import GSpinGGP.TraceFormula.LuoTorus
import GSpinGGP.GGP.MovedAniso
import GSpinGGP.Foundations.CharpolyContinuous
import GSpinGGP.Foundations.PolynomialSplitsClosed

/-!
# Elements of `𝔱⁰_♮` have no eigenvalue in `F^×`

For `x ∈ Γ(G,H)` with torus `T = T_x` and `X ∈ 𝔱⁰_♮(T)` (`IsGammaEltLie`), the endomorphism
`N = ad X` of `W` has no eigenvector with eigenvalue in `F^×`
(`GGPData.eq_zero_of_adV_eq_smul_of_isGammaEltLie`). Hence the characteristic polynomial of `N` does
not split over `F` unless `N = 0` (`GGPData.not_splits_charpoly_adV_of_isGammaEltLie`), and the
same holds for the component of `(X, X) ∈ 𝔤⁰` on the odd-dimensional one of `W`, `V`
(`GGPData.not_splits_oddCharpoly_diagLie`). Since splitting is a closed condition
(`isClosed_setOf_splits`), the elements of `𝔤⁰` whose odd-dimensional component has a non-split
characteristic polynomial form an open set (`GGPData.isOpen_setOf_not_splits_oddCharpoly`), which
contains `(X, X)` for every `X ∈ 𝔱⁰_♮` with `ad X ≠ 0`.

These are the facts on `𝔱⁰_♮` used in the end step of Thesis Prop 12.1.1(i), (12.1.18)–(12.1.19)
(compare BP Astérisque 418, §11.2, pp. 244–246, and (3.4.6), p. 71: the regular elements of `𝔱⁰_♮`
with `ad X ≠ 0` are not conjugate into a split Cartan subalgebra of the odd-dimensional factor).

The eigenvector argument: if `N u = μ u`, `μ ≠ 0`, `u ≠ 0`, then `u` is isotropic and there is an
isotropic `f` with `N f = -μ f` and `⟨u, f⟩ = 1`, both orthogonal to `W'_x = ker N`. The rotation
`v ↦ ⟨f, v⟩ u - ⟨u, v⟩ f` is skew and commutes with `N`, so it is `ad Z` for some `Z ∈ so(W)` lying
in `𝔱⁰` by the regularity clause of `IsGammaEltLie`; hence `P(x)` commutes with it and is diagonal
on `u, f`. The hyperbolic torus of the plane `⟨u, f⟩` then lies in `T_x(F)`, which is compact modulo
the centre: impossible (as in `anisotropic_orthogonal_fixedSub_of_isGammaElt`).
-/

noncomputable section

open Module Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-- For `x ∈ Γ(G,H)` and vectors `a, b` of `W`, `t ↦ polar(a, P(t) b)` is bounded on `T_x(F)`:
it is continuous and factors through the compact `T_x(F)/A(F)`. -/
theorem exists_bound_polar_specP_torusOf {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    (a b : Fin d.m → F) :
    ∃ R : ℝ, ∀ t ∈ d.torusOf x, ‖QuadraticMap.polar d.QW a (specP d.QW t b)‖ ≤ R := by
  have : CompactSpace (d.TorusQuot (d.torusOf x)) := hx.2.2
  let φ : ↥(d.torusOf x) → F := fun t =>
    QuadraticMap.polar d.QW a (specP d.QW (t : ↥(GSpin d.QW)) b)
  have hPc : Continuous fun t : ↥(d.torusOf x) => specP d.QW (t : ↥(GSpin d.QW)) b := by
    have hn : Continuous fun t : ↥(d.torusOf x) =>
        ((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    simp only [specP_apply_eq]
    exact (IsModuleTopology.continuous_of_linearMap (CliffordAlgebra.ιInv d.QW)).comp
      ((Units.continuous_val.comp hn).mul (continuous_const.mul (Units.continuous_coe_inv.comp hn)))
  have hφc : Continuous φ :=
    (LinearMap.continuous_of_finiteDimensional (QuadraticMap.polarBilin d.QW a)).comp hPc
  have hφinv : ∀ a' b' : ↥(d.torusOf x),
      (QuotientGroup.leftRel (d.scalarsIn (d.torusOf x))) a' b' → φ a' = φ b' := by
    intro a' b' hab
    obtain ⟨c, hc⟩ := (Subgroup.mem_subgroupOf).1 (QuotientGroup.leftRel_apply.1 hab)
    have hb : (b' : ↥(GSpin d.QW)) = (a' : ↥(GSpin d.QW)) * scalarGSpin d.QW c := by
      rw [hc]; simp
    simp only [φ, hb, map_mul, specP_scalarGSpin_eq_one, mul_one]
  let ψ : d.TorusQuot (d.torusOf x) → F := Quotient.lift φ hφinv
  have hψc : Continuous ψ := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr hφc
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hψc.continuousOn
  exact ⟨C, fun t ht => hC (QuotientGroup.mk ⟨t, ht⟩) (Set.mem_univ _)⟩

/-- **`ad X`, `X ∈ 𝔱⁰_♮(T_x)`, has no eigenvalue in `F^×`**: for `x ∈ Γ(G,H)`, `X ∈ 𝔱⁰_♮(T_x)`,
`μ ≠ 0` and `ad X u = μ u`, `u = 0`. -/
theorem eq_zero_of_adV_eq_smul_of_isGammaEltLie {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    {X : CliffordAlgebra d.QW} (hX : d.IsGammaEltLie (d.torusOf x) X) {μ : F} (hμ : μ ≠ 0)
    {u : Fin d.m → F} (hu : adV d.QW X u = μ • u) : u = 0 := by
  classical
  by_contra hu0
  set N := adV d.QW X with hN
  set B := bform d.QW with hB
  have hXg : X ∈ gspin d.QW := hX.1.1.1
  have hsk : ∀ a b, B (N a) b = -B a (N b) := bform_adV hXg
  have hBc : ∀ a b, B a b = B b a := fun a b => bform_comm d.QW a b
  have hfixx : commonFixed (d.torusOf x) = fixedSub x := d.commonFixed_torusOf x
  have hker : LinearMap.ker N = fixedSub x := d.ker_adV_eq_fixedSub hX
  have hss : N.IsSemisimple := isSemisimple_adV hXg
    (d.isSS_of_commute_of_isGammaElt hx hXg (hX.1.2.1 x (d.self_mem_torusOf x))
      (fun v hv => hX.1.2.2 v (by rw [hfixx]; exact hv)))
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  -- eigenvectors for `±μ` are isotropic and orthogonal to `ker N`
  have hiso : ∀ {ν : F} {v : Fin d.m → F}, ν ≠ 0 → N v = ν • v → B v v = 0 := by
    intro ν v hν hv
    have h := hsk v v
    simp only [hv, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    have : (2 * ν) * B v v = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 hν)
  have horth : ∀ {ν : F} {v : Fin d.m → F}, ν ≠ 0 → N v = ν • v →
      ∀ w ∈ LinearMap.ker N, B v w = 0 := by
    intro ν v hν hv w hw
    have h := hsk v w
    rw [LinearMap.mem_ker.mp hw, map_zero, neg_zero, hv, map_smul, LinearMap.smul_apply,
      smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hν
  -- an eigenvector `f` for `-μ` with `B u f = 1`
  obtain ⟨f, hf, huf⟩ : ∃ f : Fin d.m → F, N f = (-μ) • f ∧ B u f = 1 := by
    set M : Module.End F (Fin d.m → F) := N - algebraMap F _ (-μ) with hM
    have hMs : M.IsSemisimple := Module.End.isSemisimple_sub_algebraMap_iff.mpr hss
    have hc := isCompl_ker_range_of_isSemisimple hMs
    have hMv : ∀ v, M v = N v + μ • v := fun v => by
      simp [hM, Module.algebraMap_end_apply, sub_neg_eq_add]
    have hur : ∀ r ∈ LinearMap.range M, B u r = 0 := by
      rintro _ ⟨w, rfl⟩
      rw [hMv, map_add, map_smul, smul_eq_mul, ← neg_neg (B u (N w)), ← hsk, hu, map_smul,
        LinearMap.smul_apply, smul_eq_mul]
      ring
    obtain ⟨w, hw⟩ : ∃ w, B u w ≠ 0 := by
      by_contra h
      push Not at h
      exact hu0 (d.nondeg.1 u h)
    obtain ⟨k, hk, r, hr, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := w))
    rw [map_add, hur r hr, add_zero] at hw
    refine ⟨(B u k)⁻¹ • k, ?_, ?_⟩
    · have hk' : N k + μ • k = 0 := by rw [← hMv]; exact LinearMap.mem_ker.mp hk
      rw [map_smul, smul_comm, neg_smul, eq_neg_of_add_eq_zero_left hk']
    · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
  have hf0 : f ≠ 0 := by rintro rfl; simp at huf
  have huu := hiso hμ hu
  have hff := hiso (neg_ne_zero.mpr hμ) hf
  have hfu : B f u = 1 := by rw [hBc, huf]
  have huK := horth hμ hu
  have hfK := horth (neg_ne_zero.mpr hμ) hf
  -- the rotation `A v = B f v • u - B u v • f` of the plane `⟨u, f⟩`
  set A : Module.End F (Fin d.m → F) := (B f).smulRight u - (B u).smulRight f with hA
  have hAv : ∀ v, A v = B f v • u - B u v • f := fun v => rfl
  have hAsk : ∀ a b, B (A a) b = -B a (A b) := by
    intro a b
    simp only [hAv, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hBc a u, hBc a f]
    ring
  have hBfN : ∀ v, B f (N v) = μ * B f v := fun v => by
    rw [← neg_neg (B f (N v)), ← hsk, hf, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  have hBuN : ∀ v, B u (N v) = -(μ * B u v) := fun v => by
    rw [← neg_neg (B u (N v)), ← hsk, hu, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hAN : A * N = N * A := by
    refine LinearMap.ext fun v => ?_
    simp only [mul_apply_eq_comp, hAv, map_sub, map_smul, hu, hf, hBfN, hBuN]
    module
  -- `A = ad Z` with `Z ∈ 𝔱⁰`, so `P(x)` commutes with `A`
  obtain ⟨Z, hZs, hZA⟩ := GSpinGGP.exists_mem_soSub_adV_eq d.nondeg A hAsk
  have hZX : Z * X = X * Z := by
    have hmem : Z * X - X * Z ∈ soSub d.QW := by
      have := (soSub d.QW).lie_mem hZs hX.1.1
      rwa [Ring.lie_def] at this
    have h0 := eq_zero_of_mem_soSub_of_adV_eq_zero d.nondeg hmem (by
      rw [adV_commutator hZs.1 hXg, hZA, ← hN, hAN, sub_self])
    exact sub_eq_zero.mp h0
  have hZT : Z ∈ d.lieTorus (d.torusOf x) := hX.2.2 Z hZs hZX fun w hw => by
    rw [hfixx, ← hker] at hw
    rw [hZA, hAv, huK w hw, hfK w hw, zero_smul, zero_smul, sub_zero]
  set P : Module.End F (Fin d.m → F) := (specP d.QW x : Module.End F (Fin d.m → F)) with hP
  have hPA : P * A = A * P := by
    have h := commute_specP_adV d.QW hZs.1 (hZT.2.1 x (d.self_mem_torusOf x))
    rw [hZA] at h
    exact h.eq
  have hPc : ∀ v, P (A v) = A (P v) := fun v => LinearMap.congr_fun hPA v
  have hAu : A u = u := by rw [hAv, hfu, huu, one_smul, zero_smul, sub_zero]
  have hAf : A f = -f := by rw [hAv, hff, huf, one_smul, zero_smul, zero_sub]
  -- `P(x)` is diagonal on `u, f`
  have hPu : P u = B f (P u) • u := by
    have h1 : A (P u) = P u := by rw [← hPc, hAu]
    have h2 : B u (P u) = 0 := by
      have := congrArg (B u) h1
      rw [hAv, map_sub, map_smul, map_smul, huu, huf, smul_eq_mul, smul_eq_mul] at this
      linear_combination -this / 2
    conv_lhs => rw [← h1]
    rw [hAv, h2, zero_smul, sub_zero]
  have hPf : P f = B u (P f) • f := by
    have h1 : A (P f) = -P f := by rw [← hPc, hAf, map_neg]
    have h2 : B f (P f) = 0 := by
      have := congrArg (B f) h1
      rw [hAv, map_sub, map_smul, map_smul, hfu, hff, map_neg, smul_eq_mul, smul_eq_mul] at this
      linear_combination this / 2
    calc P f = -A (P f) := by rw [h1, neg_neg]
      _ = _ := by rw [hAv, h2, zero_smul, zero_sub, neg_neg]
  obtain ⟨α, hPu'⟩ : ∃ α : F, P u = α • u := ⟨_, hPu⟩
  obtain ⟨β, hPf'⟩ : ∃ β : F, P f = β • f := ⟨_, hPf⟩
  have hBP : B (P u) (P f) = B u f := by
    have h := polar_isometry (specPIso x).toIsometry u f
    rw [polar_eq_two_mul_bform, polar_eq_two_mul_bform] at h
    exact mul_left_cancel₀ h2 h
  have hαβ : α * β = 1 := by
    rw [hPu', hPf', map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, huf]
      at hBP
    linear_combination hBP
  have hα0 : α ≠ 0 := left_ne_zero_of_mul_eq_one hαβ
  have hβ : β = α⁻¹ := eq_inv_of_mul_eq_one_right hαβ
  -- the hyperbolic pair `u, g = f / 2`
  set g : Fin d.m → F := (2 : F)⁻¹ • f with hg
  have hpol : ∀ a b, QuadraticMap.polar d.QW a b = 2 * B a b := fun a b =>
    polar_eq_two_mul_bform d.QW a b
  have hQu : d.QW u = 0 := by
    rw [← QuadraticMap.associated_eq_self_apply F d.QW u]; exact huu
  have hQg : d.QW g = 0 := by
    rw [← QuadraticMap.associated_eq_self_apply F d.QW g]
    change B g g = 0
    rw [hg, map_smul, map_smul, LinearMap.smul_apply, hff, smul_zero, smul_zero]
  have hpug : QuadraticMap.polar d.QW u g = 1 := by
    rw [hpol, hg, map_smul, smul_eq_mul, huf]; field_simp
  have hpgu : QuadraticMap.polar d.QW g u = 1 := by rw [QuadraticMap.polar_comm, hpug]
  have hpuu : QuadraticMap.polar d.QW u u = 0 := by rw [hpol, huu, mul_zero]
  have hPg : P g = α⁻¹ • g := by
    rw [hg, map_smul, hPf', hβ, smul_smul, smul_smul, mul_comm]
  -- the hyperbolic torus of `⟨u, g⟩` lies in `T_x(F)`
  have key : ∀ s : Fˣ, ∃ t ∈ d.torusOf x, specP d.QW t u = (s : F) • u := by
    intro s
    set t := hypGSpin (Q := d.QW) hQu hQg hpug s⁻¹ with htdef
    have hcx := commute_hypUnit (Q := d.QW) hQu hQg hpug (g := x) (s := Units.mk0 α hα0)
      (by rw [Units.val_mk0]; exact hPu')
      (by rw [Units.val_inv_eq_inv_val, Units.val_mk0]; exact hPg) s⁻¹
    refine ⟨t, ⟨?_, fun v hv => ?_⟩, ?_⟩
    · change t ∈ Subgroup.centralizer {x}
      rw [Subgroup.mem_centralizer_singleton_iff]
      exact Subtype.ext (Units.ext hcx.eq.symm)
    · rw [← hker] at hv
      have h1 : QuadraticMap.polar d.QW g v = 0 := by
        rw [hpol, hg, map_smul, LinearMap.smul_apply, hfK v hv, smul_zero, mul_zero]
      have h2' : QuadraticMap.polar d.QW u v = 0 := by rw [hpol, huK v hv, mul_zero]
      rw [htdef, specP_hypGSpin, h1, h2']
      simp
    · rw [htdef, specP_hypGSpin, hpgu, hpuu]
      simp only [inv_inv, one_smul]
      module
  obtain ⟨R, hR⟩ := d.exists_bound_polar_specP_torusOf hx g u
  obtain ⟨s, hs⟩ := NormedField.exists_lt_norm F (max R 1)
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hs
    linarith [le_max_right R 1]
  obtain ⟨t, ht, htu⟩ := key (Units.mk0 s hs0)
  have hb := hR t ht
  rw [htu, Units.val_mk0, QuadraticMap.polar_smul_right, hpgu, smul_eq_mul, mul_one] at hb
  linarith [le_max_left R 1]

/-- `ad X` is semisimple for `X ∈ 𝔱⁰_♮(T_x)`, `x ∈ Γ(G,H)`. -/
theorem isSemisimple_adV_of_isGammaEltLie {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    {X : CliffordAlgebra d.QW} (hX : d.IsGammaEltLie (d.torusOf x) X) :
    (adV d.QW X).IsSemisimple :=
  isSemisimple_adV hX.1.1.1
    (d.isSS_of_commute_of_isGammaElt hx hX.1.1.1 (hX.1.2.1 x (d.self_mem_torusOf x))
      (fun v hv => hX.1.2.2 v (by rw [d.commonFixed_torusOf x]; exact hv)))

/-- **The characteristic polynomial of `ad X`, `X ∈ 𝔱⁰_♮(T_x)`, does not split unless `ad X = 0`**:
its roots in `F` are eigenvalues, hence `0` (`eq_zero_of_adV_eq_smul_of_isGammaEltLie`); a split
characteristic polynomial with only the root `0` makes `ad X` nilpotent, and `ad X` is
semisimple. -/
theorem not_splits_charpoly_adV_of_isGammaElt {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    {X : CliffordAlgebra d.QW} (hX : d.IsGammaEltLie (d.torusOf x) X) (hN : adV d.QW X ≠ 0) :
    ¬ (adV d.QW X).charpoly.Splits := by
  intro hs
  set N := adV d.QW X with hNdef
  have hroots : ∀ a ∈ N.charpoly.roots, a = 0 := by
    intro a ha
    by_contra ha0
    have hr : N.charpoly.IsRoot a := (mem_roots (LinearMap.charpoly_monic N).ne_zero).mp ha
    obtain ⟨v, hv⟩ :=
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly N a).mpr hr).exists_hasEigenvector
    exact hv.2 (d.eq_zero_of_adV_eq_smul_of_isGammaEltLie hx hX ha0 hv.apply_eq_smul)
  have hcp : N.charpoly = Polynomial.X ^ N.charpoly.roots.card := by
    conv_lhs => rw [hs.eq_prod_roots_of_monic (LinearMap.charpoly_monic N),
      Multiset.eq_replicate.mpr ⟨rfl, hroots⟩]
    rw [Multiset.map_replicate, Multiset.prod_replicate, map_zero, sub_zero]
  have hnil : IsNilpotent N := ⟨N.charpoly.roots.card, by
    have h := LinearMap.aeval_self_charpoly N
    rwa [hcp, map_pow, aeval_X] at h⟩
  exact hN (Module.End.eq_zero_of_isNilpotent_isSemisimple hnil
    (d.isSemisimple_adV_of_isGammaEltLie hx hX))

/-- `ad X`, `X ∈ 𝔱⁰_♮(T)`, `T ∈ 𝒯`, has no eigenvalue in `F^×`. -/
theorem eq_zero_of_isGammaEltLie_of_adV_eq_smul (T : d.GammaTorus) {X : CliffordAlgebra d.QW}
    (hX : d.IsGammaEltLie T.val X) {μ : F} (hμ : μ ≠ 0) {u : Fin d.m → F}
    (hu : adV d.QW X u = μ • u) : u = 0 := by
  obtain ⟨_, x, hx, rfl⟩ := T
  exact d.eq_zero_of_adV_eq_smul_of_isGammaEltLie hx hX hμ hu

/-- The characteristic polynomial of `ad X`, `X ∈ 𝔱⁰_♮(T)`, `T ∈ 𝒯`, does not split unless
`ad X = 0`. -/
theorem not_splits_charpoly_adV_of_isGammaEltLie (T : d.GammaTorus) {X : CliffordAlgebra d.QW}
    (hX : d.IsGammaEltLie T.val X) (hN : adV d.QW X ≠ 0) :
    ¬ (adV d.QW X).charpoly.Splits := by
  obtain ⟨_, x, hx, rfl⟩ := T
  exact d.not_splits_charpoly_adV_of_isGammaElt hx hX hN

/-- The characteristic polynomial of the component of `Y ∈ 𝔤⁰` on the odd-dimensional one of
`W`, `V` (`dim V = dim W + 2r + 1`). -/
def oddCharpoly (Y : d.ambient) : F[X] :=
  if Odd d.m then (adV d.QW Y.1).charpoly else (adV d.QV Y.2).charpoly

/-- **The elements of `𝔤⁰` whose odd-dimensional component has a non-split characteristic
polynomial form an open set** (`isClosed_setOf_splits`). -/
theorem isOpen_setOf_not_splits_oddCharpoly :
    IsOpen {Y : d.ambient | ¬ (d.oddCharpoly Y).Splits} := by
  have : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  suffices hc : IsClosed {Y : d.ambient | (d.oddCharpoly Y).Splits} from hc.isOpen_compl
  unfold oddCharpoly
  split_ifs with hm
  · refine isClosed_setOf_splits (fun Y => LinearMap.charpoly_monic _)
      (fun Y => LinearMap.charpoly_natDegree _) fun k => ?_
    exact continuous_charpoly_coeff_of_continuous LinearMap.id Function.injective_id
      (fun Y : d.ambient => adV d.QW Y.1) (fun v =>
        (IsModuleTopology.continuous_of_linearMap
          ((LinearMap.applyₗ v).comp (adV d.QW))).comp _root_.continuous_fst) k
  · refine isClosed_setOf_splits (fun Y => LinearMap.charpoly_monic _)
      (fun Y => LinearMap.charpoly_natDegree _) fun k => ?_
    exact continuous_charpoly_coeff_of_continuous LinearMap.id Function.injective_id
      (fun Y : d.ambient => adV d.QV Y.2) (fun v =>
        (IsModuleTopology.continuous_of_linearMap
          ((LinearMap.applyₗ v).comp (adV d.QV))).comp _root_.continuous_snd) k

/-- **For `X ∈ 𝔱⁰_♮(T)` with `ad X ≠ 0`, the odd-dimensional component of `(X, X)` has a non-split
characteristic polynomial**: on `V = W ⊕ Z`, `ad (X, X)` is `ad X ⊕ 0`. -/
theorem not_splits_oddCharpoly_diagLie (T : d.GammaTorus) {X : CliffordAlgebra d.QW}
    (hX : d.IsGammaEltLie T.val X) (hN : adV d.QW X ≠ 0) :
    ¬ (d.oddCharpoly (d.diagLie X)).Splits := by
  have h1 := d.not_splits_charpoly_adV_of_isGammaEltLie T hX hN
  have hXg : X ∈ gspin d.QW := hX.1.1.1
  unfold oddCharpoly diagLie
  split_ifs with hm
  · exact h1
  · have he : adV d.QV (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) X) =
        (adV d.QW X).prodMap (0 : Module.End F d.Z) := by
      refine LinearMap.ext fun wz => ?_
      obtain ⟨w, z⟩ := wz
      rw [d.adV_map_inl hXg w z]
      rfl
    rw [he, LinearMap.charpoly_prodMap, LinearMap.charpoly_zero]
    intro hs
    exact h1 (hs.of_dvd (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero
      (pow_ne_zero _ X_ne_zero)) (dvd_mul_right _ _))

end GGPData

end GSpinGGP
