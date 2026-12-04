/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.FixDescent
import GSpinGGP.GGP.Steinberg
import GSpinGGP.Foundations.NearCentralizer
import GSpinGGP.Foundations.IsometryDet
import GSpinGGP.Foundations.CharpolyLimit
import GSpinGGP.TraceFormula.GermTranslate
import GSpinGGP.GGP.MovedCentralizer
import GSpinGGP.GGP.TorusCount

/-!
# Neighbourhoods of a semisimple element of `GSpin(W)`

Group-theoretic input for the descent of `m_{geom,s}` near a semisimple `x ∈ GSpin(W)(F)` with
`x̄ ≠ 1` (Thesis Prop 12.1.1(i), §6.5; BP Astérisque 418, §11.1–11.2, pp. 238–243).

* `exists_reverse_mul_eq_algebraMap`, `sq_eq_one_of_conj_eq_mul_scalarGSpin`: `ḡ g` is a scalar
  for `g ∈ GSpin(V)` (`ḡ` the reversal), so `g u g⁻¹ = c u` with `c ∈ F^×` forces `c = ±1`.
* `even_finrank_movedSub`: `dim W''_x` is even for semisimple `x`.
* `exists_nhds_conj_eq_pm`: for `y, z ∈ Z(x)` near `x`, an element conjugating `y` to `z`
  modulo scalars conjugates `x` to `± x`.
* `exists_nhds_centralizer_diag_le`: `G_y ⊆ G_x` for `y ∈ Z(x)` near `x`, on
  `G = GSpin(W) × GSpin(V)`.
* `exists_nhds_deltaGGP_eq`: `Δ(u) = Δ(x)` for `u ∈ T_x` near `x` (`F` non-archimedean).
* `torusOf_fixMap_mul_gen`: `T_y = μ(T'_{y'}) · T_u` for `y = μ(y') u` with `G_y ⊆ G_x`.
* `descended_mul_scalar`: `θ(ι(g') · diag(u))` depends on `u` only modulo the scalars.

The two neighbourhood statements are the clauses "`G_y ⊆ G_x`" and "`G`-conjugate elements of
`Z(x)` are `Z(x)`-conjugate up to `± x`" of a `G`-good neighbourhood (Thesis Prop 12.1.1, after
Waldspurger), proved here near `x` from the semicontinuity of the rank
(`exists_nhds_commute_of_mul_eq_mul`).
-/

noncomputable section

open Filter Topology Module CliffordAlgebra

namespace GSpinGGP

/-! ## 1. The reversal norm on `GSpin(V)` -/

section Norm

variable {K : Type*} [Field K] [Invertible (2 : K)] {V : Type*} [AddCommGroup V] [Module K V]
  [Module.Finite K V]

/-- **`ḡ g` is a scalar** for `g ∈ GSpin(V)`, `ḡ` the reversal: it is even and commutes with
`ι(V)`, since `g ι(v) g⁻¹ = ι(P(g) v)` and its reversal `ḡ⁻¹ ι(v) ḡ = ι(P(g) v)` give
`ḡ g ι(v) = ḡ ι(P(g)v) g = ι(v) ḡ g`. -/
theorem exists_reverse_mul_eq_algebraMap {Q : QuadraticForm K V} (hQ : IsNondeg Q) (g : GSpin Q) :
    ∃ r : K, reverse ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
      ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = algebraMap K _ r := by
  set a : CliffordAlgebra Q := ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  set b : CliffordAlgebra Q := (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) :
    CliffordAlgebra Q)
  have hba : b * a = 1 := Units.inv_mul _
  have h0 : a ∈ evenOdd Q 0 := mem_evenOdd_zero_of_mem_GSpin g
  refine eq_algebraMap_of_commute_ι hQ ?_ fun v => ?_
  · have := SetLike.mul_mem_graded ((reverse_mem_evenOdd_iff Q).mpr h0) h0
    simpa using this
  · have h1 : ι Q (specP Q g v) = a * ι Q v * b := ι_specP g v
    have h2 : ι Q (specP Q g v) = reverse b * ι Q v * reverse a := by
      rw [← reverse_ι, h1, reverse.map_mul, reverse.map_mul, reverse_ι, mul_assoc]
    have h3 : a * ι Q v = ι Q (specP Q g v) * a := by
      rw [h1, mul_assoc _ b a, hba, mul_one]
    have hrev : reverse a * reverse b = 1 := by
      rw [← reverse.map_mul, hba, reverse.map_one]
    calc ι Q v * (reverse a * a) = (reverse a * reverse b) * ι Q v * (reverse a * a) := by
          rw [hrev, one_mul]
      _ = reverse a * (reverse b * ι Q v * reverse a) * a := by noncomm_ring
      _ = reverse a * a * ι Q v := by rw [← h2, mul_assoc, ← h3, mul_assoc]

/-- **Conjugation can only change a sign**: if `g u g⁻¹ = c u` in `GSpin(V)` with `c ∈ K^×`, then
`c² = 1` (compare `w̄ w` on both sides: `ḡ g`, `ḡ⁻¹ g⁻¹` are inverse scalars, so
`(g u g⁻¹)‾ (g u g⁻¹) = ū u`, while `(c u)‾ (c u) = c² ū u`, and `ū u ≠ 0`). -/
theorem sq_eq_one_of_conj_eq_mul_scalarGSpin {Q : QuadraticForm K V} (hQ : IsNondeg Q)
    {u g : GSpin Q} {c : Kˣ} (h : g * u * g⁻¹ = u * scalarGSpin Q c) : (c : K) ^ 2 = 1 := by
  set a : CliffordAlgebra Q := ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  set b : CliffordAlgebra Q := (((g⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  set U : CliffordAlgebra Q := ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  have hab : a * b = 1 := by
    show (((g * g⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 1
    simp
  obtain ⟨r, hr⟩ := exists_reverse_mul_eq_algebraMap hQ g
  obtain ⟨r', hr'⟩ := exists_reverse_mul_eq_algebraMap hQ g⁻¹
  obtain ⟨s, hs⟩ := exists_reverse_mul_eq_algebraMap hQ u
  change reverse a * a = _ at hr
  change reverse b * b = _ at hr'
  change reverse U * U = _ at hs
  have hh : a * U * b = U * algebraMap K _ (c : K) := by
    have := congrArg (fun w : GSpin Q => ((w : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) h
    simp only [Subgroup.coe_mul, Units.val_mul] at this
    exact this
  -- `r r' = 1`
  have hrr : algebraMap K (CliffordAlgebra Q) (r * r') = 1 := by
    have e : reverse (a * b) * (a * b) = 1 := by rw [hab, reverse.map_one, one_mul]
    rw [reverse.map_mul, show reverse b * reverse a * (a * b) = reverse b * (reverse a * a) * b by
      noncomm_ring, hr, ← Algebra.commutes, mul_assoc, hr', ← map_mul] at e
    exact e
  have e1 : reverse (a * U * b) * (a * U * b) = algebraMap K _ s := by
    rw [reverse.map_mul, reverse.map_mul,
      show reverse b * (reverse U * reverse a) * (a * U * b) =
        reverse b * (reverse U * (reverse a * a) * U) * b by noncomm_ring, hr,
      show reverse U * algebraMap K _ r * U = algebraMap K _ r * (reverse U * U) by
        rw [← Algebra.commutes, mul_assoc], hs, ← map_mul, ← Algebra.commutes, mul_assoc, hr',
      ← map_mul]
    have hrr' : r * r' = 1 := (algebraMap K (CliffordAlgebra Q)).injective (by rw [hrr, map_one])
    congr 1
    linear_combination s * hrr'
  have e2 : reverse (U * algebraMap K _ (c : K)) * (U * algebraMap K _ (c : K)) =
      algebraMap K _ ((c : K) ^ 2 * s) := by
    rw [reverse.map_mul, reverse.commutes,
      show algebraMap K _ (c : K) * reverse U * (U * algebraMap K _ (c : K)) =
        algebraMap K _ (c : K) * (reverse U * U) * algebraMap K _ (c : K) by noncomm_ring, hs,
      ← map_mul, ← map_mul, sq]
    ring_nf
  rw [hh, e2] at e1
  have hinj := (algebraMap K (CliffordAlgebra Q)).injective
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [map_zero] at hs
    have hU : reverse U = 0 := by
      have := congrArg (· * ((u⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ).val) hs
      simpa [U, mul_assoc] using this
    have : U = 0 := by rw [← reverse_reverse U, hU, map_zero]
    exact (u : (CliffordAlgebra Q)ˣ).ne_zero this
  have := hinj e1
  exact (mul_eq_right₀ hs0).mp this

end Norm

/-! ## 2. `dim W''_x` is even -/

section Even

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

/-- **`dim W''_x` is even** for semisimple `x` (`W''_x = Im(P(x) − 1)`): `P(x)` restricted to
`W''_x` is an isometry of the nondegenerate form `b|_{W''_x}` of determinant `1`
(`det P(x) = 1`, and `P(x) = 1` on `W'_x`) without fixed vectors
(`even_finrank_of_isOrthogonal`). -/
theorem even_finrank_movedSub {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {Q : QuadraticForm F V} (hQ : IsNondeg Q) (x : GSpin Q)
    (hss : IsSS F ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) :
    Even (Module.finrank F ↥(movedSub x)) := by
  set P : Module.End F V := (specP Q x : V →ₗ[F] V) with hP
  have hdisj : fixedSub x ⊓ movedSub x = ⊥ := fixedSub_inf_movedSub_of_isSS x hss
  have hc : IsCompl (fixedSub x) (movedSub x) := isCompl_fixedSub_movedSub x hdisj
  have hmaps : ∀ v ∈ movedSub x, P v ∈ movedSub x := by
    rintro _ ⟨w, rfl⟩
    refine ⟨P w, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, hP]
  have hfix : ∀ v ∈ fixedSub x, P v ∈ fixedSub x := fun v hv => by
    rw [(mem_fixedSub_iff x v).mp hv]; exact hv
  set h : Module.End F (movedSub x) := P.restrict hmaps
  set B : LinearMap.BilinForm F (movedSub x) := (bform Q).restrict (movedSub x)
  have hB : B.Nondegenerate := by
    refine LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal _
      (LinearMap.IsSymm.isRefl (QuadraticForm.associated_isSymm (S := F) Q)) ?_
    rw [Submodule.disjoint_def]
    intro w hw hwo
    have hall : ∀ v, bform Q w v = 0 := by
      intro v
      have hv : v ∈ fixedSub x ⊔ movedSub x := hc.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨a, ha, m, hm, rfl⟩ := Submodule.mem_sup.mp hv
      rw [map_add, show bform Q w a = 0 by
        rw [QuadraticMap.associated_isSymm F Q]
        exact fixedSub_orthogonal_movedSub x a ha w hw]
      rw [zero_add, QuadraticMap.associated_isSymm F Q]
      exact hwo m hm
    exact (isNondeg_iff Q).mp hQ w hall
  have hh : ∀ u v, B (h u) (h v) = B u v := fun u v => bform_specP x u v
  have hdet : LinearMap.det h = 1 := by
    have h1 := det_eq_det_restrict_mul_det_restrict hc hfix hmaps
    rw [det_specP] at h1
    have h2 : LinearMap.det (P.restrict hfix) = 1 := by
      have : P.restrict hfix = LinearMap.id := by
        ext ⟨v, hv⟩
        exact (mem_fixedSub_iff x v).mp hv
      rw [this, LinearMap.det_id]
    rw [h2, one_mul] at h1
    exact h1.symm
  have hker : LinearMap.ker (h - 1) = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    have hw' : P w = w := by
      have := congrArg Subtype.val (LinearMap.mem_ker.mp hw)
      simpa [h, sub_eq_zero] using this
    have : (w : V) ∈ fixedSub x ⊓ movedSub x := ⟨(mem_fixedSub_iff x w).mpr hw', w.property⟩
    rw [hdisj] at this
    exact (Submodule.mem_bot F).mpr (Subtype.ext ((Submodule.mem_bot F).mp this))
  exact even_finrank_of_isOrthogonal two_ne_zero hB hh hdet hker

end Even

/-! ## 3. Conjugacy and centralizers near `x` -/

section Conj

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

/-- **Conjugacy near a semisimple element of `GSpin(V)`**: for `y, z ∈ Z(x)` near `x`, an element
`g` with `g y g⁻¹ = z c` (`c ∈ F^×`) conjugates `x` to `± x`.  In `SO(V)`,
`P(g) P(y) P(g)⁻¹ = P(z)` with `P(y), P(z) ∈ Z(P(x))` near the semisimple `P(x)`, so `P(g)`
commutes with `P(x)` (`exists_nhds_commute_of_mul_eq_mul`); hence `g x g⁻¹ = x c'` with
`c'² = 1` (`sq_eq_one_of_conj_eq_mul_scalarGSpin`). -/
theorem exists_nhds_conj_eq_pm_of_isSS {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [TopologicalSpace V] [IsModuleTopology F V]
    {Q : QuadraticForm F V} (hQ : IsNondeg Q) (x : GSpin Q)
    (hss : IsSS F ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, y * x = x * y → z * x = x * z →
      ∀ (g : GSpin Q) (c : Fˣ), g * y * g⁻¹ = z * scalarGSpin Q c →
        g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin Q (-1) := by
  set P : GSpin Q → Module.End F V := fun g => (specP Q g : V →ₗ[F] V) with hP
  have hPmul : ∀ a b, P (a * b) = P a * P b := fun a b =>
    LinearMap.ext fun v => specP_mul_apply a b v
  have hPone : ∀ c : Fˣ, P (scalarGSpin Q c) = 1 := fun c =>
    LinearMap.ext fun v => by simp [hP, specP_scalarGSpin_eq_one]
  have hPc : Continuous P := continuous_specP_toEnd continuous_id
  have hs : IsSS F (P x) := isSS_of_isSemisimple (isSemisimple_specP_of_isSS Q x hss)
  obtain ⟨U₀, hU₀, hmain⟩ := exists_nhds_commute_of_mul_eq_mul (𝕜 := F) hs
  refine ⟨P ⁻¹' U₀, hPc.continuousAt.preimage_mem_nhds hU₀,
    fun y hy z hz hyx hzx g c h => ?_⟩
  have hcy : Commute (P y) (P x) := by
    show P y * P x = P x * P y
    rw [← hPmul, ← hPmul, hyx]
  have hcz : Commute (P z) (P x) := by
    show P z * P x = P x * P z
    rw [← hPmul, ← hPmul, hzx]
  have hgyz : P g * P y = P z * P g := by
    have h' : g * y = z * scalarGSpin Q c * g := by rw [← h]; group
    rw [← hPmul, h', hPmul, hPmul, hPone, mul_one]
  have hgx := hmain (P y) hy (P z) hz hcy hcz (P g) hgyz
  have hspec : specP Q (g * x * g⁻¹) = specP Q x := by
    apply LinearEquiv.toLinearMap_injective
    change P (g * x * g⁻¹) = P x
    rw [hPmul, hPmul, hgx.eq, mul_assoc, ← hPmul, mul_inv_cancel]
    exact (LinearMap.ext fun v => by simp [hP] : P x * P 1 = P x)
  obtain ⟨c', hc'⟩ := exists_eq_mul_scalarGSpin_of_specP_eq hQ hspec
  have hsq := sq_eq_one_of_conj_eq_mul_scalarGSpin hQ hc'
  rw [sq, mul_self_eq_one_iff] at hsq
  rcases hsq with h1 | h1
  · left
    rw [hc', show c' = 1 from Units.ext h1, map_one, mul_one]
  · right
    rw [hc', show c' = -1 from Units.ext (by simpa using h1)]

/-- **Centralizers near a semisimple element of `GSpin(V)`**: for `y ∈ Z(x)` near `x`,
`Z(y) ⊆ Z(x)` in `GSpin(V)` (`exists_nhds_commute_of_mul_eq_mul` in `C(V)` with `y = z`). -/
theorem exists_nhds_centralizer_le_of_isSS {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} (x : GSpin Q)
    (hss : IsSS F ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, y * x = x * y → ∀ g : GSpin Q, g * y = y * g → g * x = x * g := by
  set D : GSpin Q → CliffordAlgebra Q := fun t => ((t : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
    with hDdef
  have hDc : Continuous D := Units.continuous_val.comp continuous_subtypeVal
  obtain ⟨U₀, hU₀, hmain⟩ := exists_nhds_commute_of_mul_eq_mul (𝕜 := F) hss
  refine ⟨D ⁻¹' U₀, hDc.continuousAt.preimage_mem_nhds hU₀, fun y hy hyx g hg => ?_⟩
  have hcy : Commute (D y) (D x) := by
    have := congrArg D hyx
    simp only [hDdef, Subgroup.coe_mul, Units.val_mul] at this
    exact this
  have hg' : D g * D y = D y * D g := by
    have := congrArg D hg
    simp only [hDdef, Subgroup.coe_mul, Units.val_mul] at this
    exact this
  exact Subtype.ext (Units.ext (hmain (D y) hy (D y) hy hcy hcy _ hg').eq)

/-- `t ↦ diag t` is continuous from `GSpin(W)(F)` to `C(W) × C(V)`. -/
theorem continuous_coe_diag (d : GGPData F) :
    Continuous fun t : ↥(GSpin d.QW) => (((d.diag t : ↥d.G) : d.ambientˣ) : d.ambient) := by
  have hval : Continuous fun t : ↥(GSpin d.QW) =>
      ((t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    Units.continuous_val.comp continuous_subtypeVal
  have hmap : Continuous (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)) :=
    IsModuleTopology.continuous_of_linearMap
      (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)).toLinearMap
  exact hval.prodMk (hmap.comp hval)

/-- `t ↦ diag t` is continuous from `GSpin(W)(F)` to `G(F)`. -/
theorem continuous_diag (d : GGPData F) : Continuous fun t : ↥(GSpin d.QW) => d.diag t := by
  refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨continuous_coe_diag d, ?_⟩) _
  have : Continuous fun t : ↥(GSpin d.QW) =>
      (((d.diag t⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient) :=
    (continuous_coe_diag d).comp continuous_inv
  simpa [map_inv] using this

namespace GGPData

variable (d : GGPData F)

/-- **Conjugacy near `x`** (the `G`-goodness clause of Thesis Prop 12.1.1 used in its proof,
proved here near `x`): for `y, z ∈ Z(x)` near `x`, an element conjugating `y` to `z` modulo
scalars conjugates `x` to `± x`. -/
theorem exists_nhds_conj_eq_pm (x : ↥(GSpin d.QW))
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW)) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, y * x = x * y → z * x = x * z →
      ∀ (g : ↥(GSpin d.QW)) (c : Fˣ), g * y * g⁻¹ = z * scalarGSpin d.QW c →
        g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin d.QW (-1) :=
  exists_nhds_conj_eq_pm_of_isSS d.nondeg x hss

/-- **`G_y ⊆ G_x` for `y ∈ Z(x)` near `x`**, on `G = GSpin(W) × GSpin(V)` (the `G`-goodness
clause of Thesis Prop 12.1.1, proved here near `x`): `diag x` is semisimple in `C(W) × C(V)`
componentwise (`isSS_incl`), so `exists_nhds_commute_of_mul_eq_mul` applies with `y = z` in
`C(W)` and in `C(V)`. -/
theorem exists_nhds_centralizer_diag_le (x : ↥(GSpin d.QW))
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW)) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, y * x = x * y →
      ∀ g : ↥d.G, g * d.diag y = d.diag y * g → g * d.diag x = d.diag x * g := by
  set D : ↥(GSpin d.QW) → d.ambient := fun t => (((d.diag t : ↥d.G) : d.ambientˣ) : d.ambient)
    with hDdef
  have hDmul : ∀ a b, D (a * b) = D a * D b := fun a b => by simp [hDdef, map_mul]
  have hs₁ : IsSS F (D x).1 := hss
  have hs₂ : IsSS F (D x).2 := d.isSS_incl hss
  obtain ⟨U₁, hU₁, h₁⟩ := exists_nhds_commute_of_mul_eq_mul (𝕜 := F) hs₁
  obtain ⟨U₂, hU₂, h₂⟩ := exists_nhds_commute_of_mul_eq_mul (𝕜 := F) hs₂
  have hU : U₁ ×ˢ U₂ ∈ 𝓝 (D x) := prod_mem_nhds hU₁ hU₂
  refine ⟨D ⁻¹' (U₁ ×ˢ U₂), (continuous_coe_diag d).continuousAt.preimage_mem_nhds hU,
    fun y hy hyx g hg => ?_⟩
  set G : d.ambient := ((g : d.ambientˣ) : d.ambient)
  have hcy : D y * D x = D x * D y := by rw [← hDmul, ← hDmul, hyx]
  have hg' : G * D y = D y * G := by
    have := congrArg (fun w : ↥d.G => ((w : d.ambientˣ) : d.ambient)) hg
    simpa [hDdef, G] using this
  have c₁ := h₁ (D y).1 hy.1 (D y).1 hy.1 (congrArg Prod.fst hcy) (congrArg Prod.fst hcy) G.1
    (congrArg Prod.fst hg')
  have c₂ := h₂ (D y).2 hy.2 (D y).2 hy.2 (congrArg Prod.snd hcy) (congrArg Prod.snd hcy) G.2
    (congrArg Prod.snd hg')
  refine Subtype.ext (Units.ext ?_)
  show G * D x = D x * G
  exact Prod.ext c₁.eq c₂.eq

/-- **Elements of `T_x` move only `W''_x`**: for `x` semisimple and `t ∈ T_x`,
`W''_t ⊆ W''_x` (`P(t) = 1` on `W'_x`, `P(t)` preserves `W''_x`, and `W = W'_x ⊕ W''_x`). -/
theorem movedSub_le_of_mem_torusOf {x t : ↥(GSpin d.QW)}
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (htx : t ∈ d.torusOf x) : movedSub t ≤ movedSub x := by
  set P : ↥(GSpin d.QW) → Module.End F (Fin d.m → F) :=
    fun g => (specP d.QW g : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) with hPdef
  have hcompl : IsCompl (fixedSub x) (movedSub x) :=
    isCompl_fixedSub_movedSub x (fixedSub_inf_movedSub_of_isSS x hss)
  have hc : Commute (P t) (P x) := by
    have hxt : Commute x t := (Subgroup.mem_centralizer_singleton_iff.mp htx.1).symm
    exact Steinberg.commute_toLinearMap (hxt.map (specP d.QW))
  rintro _ ⟨v, rfl⟩
  have hv : v ∈ fixedSub x ⊔ movedSub x := hcompl.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨a, ha, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hv
  have ha' : (P t - 1) a = 0 := by
    have := htx.2 a ha
    simp only [LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
    exact this
  show (P t - 1) (a + (P x - 1) w) ∈ movedSub x
  rw [map_add, ha', zero_add]
  refine ⟨(P t - 1) w, ?_⟩
  have := LinearMap.congr_fun
    ((hc.sub_right (Commute.one_right _)).sub_left (Commute.one_left (P x - 1))).eq w
  exact this.symm

end GGPData

end Conj

/-! ## 4. `Δ` is constant near `x` on `T_x` -/

section Delta

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]

namespace GGPData

variable (d : GGPData F)

/-- **`Δ(u) = Δ(x)` for `u ∈ T_x` near `x`** (used in Thesis Prop 12.1.1(i), (12.1.7); BP
p. 243).  For `u ∈ T_x`, `P(u) − 1` preserves `W''_x` and kills `W'_x`; its restriction to
`W''_x` depends continuously on `u` and is invertible at `x`, hence near `x`.  There
`W''_u = W''_x` and `Δ(u) = |det (P(u) − 1)|_{W''_x}|_F`, and `|·|_F` is locally constant on
`F^×` (`F` non-archimedean; the statement fails over `ℝ`). -/
theorem exists_nhds_deltaGGP_eq {x : ↥(GSpin d.QW)}
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW)) :
    ∃ U ∈ 𝓝 x, ∀ u ∈ U, u ∈ d.torusOf x → deltaGGP d u = deltaGGP d x := by
  set P : ↥(GSpin d.QW) → Module.End F (Fin d.m → F) :=
    fun g => (specP d.QW g : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) with hPdef
  set M := movedSub x with hM
  have hdisj : fixedSub x ⊓ M = ⊥ := fixedSub_inf_movedSub_of_isSS x hss
  have hcompl : IsCompl (fixedSub x) M := isCompl_fixedSub_movedSub x hdisj
  set π : (Fin d.m → F) →ₗ[F] M := M.projectionOnto (fixedSub x) hcompl.symm
  have hπ : ∀ w : M, π w = w := Submodule.projectionOnto_apply_left hcompl.symm
  set δ : ↥(GSpin d.QW) → F := fun u => LinearMap.det (π ∘ₗ (P u - 1) ∘ₗ M.subtype)
    with hδdef
  have hδc : Continuous δ :=
    (continuous_det_comp_comp_subtype M π).comp
      ((continuous_specP_toEnd continuous_id).sub continuous_const)
  have hmaps : ∀ u ∈ d.torusOf x, ∀ v ∈ M, (P u - 1) v ∈ M := fun u hu v hv => by
    have := d.movedSub_le_of_mem_torusOf hss hu ⟨v, rfl⟩
    exact this
  have hδ : ∀ (u) (hu : u ∈ d.torusOf x), δ u = LinearMap.det ((P u - 1).restrict (hmaps u hu)) :=
    fun u hu => by rw [hδdef]; exact congrArg _ (comp_comp_subtype_eq_restrict hπ _)
  have hx0 : δ x ≠ 0 := by
    rw [hδ x (d.self_mem_torusOf x), Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not,
      eq_bot_iff]
    intro w hw
    have hw' : (P x - 1) (w : Fin d.m → F) = 0 := congrArg Subtype.val hw
    have : (w : Fin d.m → F) ∈ fixedSub x ⊓ M := ⟨hw', w.property⟩
    rw [hdisj, Submodule.mem_bot] at this
    exact (Submodule.mem_bot F).mpr (Subtype.ext this)
  -- `Δ(u) = |δ(u)|` on `T_x` where `δ(u) ≠ 0`
  have hΔ : ∀ u ∈ d.torusOf x, δ u ≠ 0 → deltaGGP d u = absF (δ u) := by
    intro u hu hu0
    rw [hδ u hu] at hu0 ⊢
    have hinj : Function.Injective ((P u - 1).restrict (hmaps u hu)) := by
      rw [← LinearMap.ker_eq_bot, ← not_not (a := _ = ⊥), ← Ne,
        ← LinearMap.det_eq_zero_iff_ker_ne_bot]
      exact hu0
    have hsurj := LinearMap.injective_iff_surjective.mp hinj
    have heq : movedSub u = M := by
      refine le_antisymm (d.movedSub_le_of_mem_torusOf hss hu) fun m hm => ?_
      obtain ⟨w, hw⟩ := hsurj ⟨m, hm⟩
      refine ⟨w, ?_⟩
      exact congrArg Subtype.val hw
    unfold deltaGGP
    congr 1
    exact det_restrict_congr (by rw [Module.End.one_eq_id]) heq _ _
  refine ⟨_, inter_mem (eventually_absF_eq_of_tendsto (hδc.tendsto x) hx0)
    (hδc.continuousAt.eventually_ne hx0), fun u ⟨h1, h2⟩ hu => ?_⟩
  rw [hΔ u hu h2, hΔ x (d.self_mem_torusOf x) hx0, h1]

end GGPData

end Delta

/-! ## 5. The torus of a point `y = μ(y') u` near `x` -/

section TorusGen

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

namespace GGPData

variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- `μ(GSpin(W'_x)) ∩ T_x` is the scalars: if `μ(h') ∈ T_x`, then `P(h')` fixes `W'_x`, so `h'`
is a scalar (`ker_specP`). -/
theorem exists_eq_scalarGSpin_of_fixMap_mem_torusOf (h' : ↥(GSpin (d.restrictFix x hx).QW))
    (h : GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg h' ∈ d.torusOf x) :
    ∃ c : Fˣ, h' = scalarGSpin _ c := by
  have h1 : specP _ h' = 1 := by
    refine LinearEquiv.ext fun w => ?_
    apply d.fixIsoW_injective x
    have := h.2 _ (d.fixIsoW_mem x w)
    rw [specP_map_apply] at this
    exact this
  have hk : h' ∈ (specP _).ker := h1
  rw [ker_specP (d.restrictFix x hx).nondeg] at hk
  obtain ⟨c, hc⟩ := hk
  exact ⟨c, hc.symm⟩

/-- **The torus of `y = μ(y') u` for general semisimple `x`** (Thesis §6.5, proof of
Lemma 6.5.4 = BP Lemma 11.1.1, p. 236: `G''_y = (G'_x)''_{y'} × (G''_x)_{y''}`): for
`y' ∈ GSpin(W'_x)(F)` and `u ∈ T_x(F) ∩ Γ(G,H)` with `W'_u = W'_x`, if every element commuting
with `y = μ(y') u` commutes with `x` (`G_y ⊆ G_x`, `exists_nhds_centralizer_le_of_isSS`), then
`T_y = μ(T'_{y'}) · T_u`.  `T_x` need not be commutative.  Proof of `⊆`: `g ∈ T_y` is
`μ(g') t` with `t ∈ T_x` (`exists_map_mul_of_commute`); then `μ((y'g')⁻¹ g'y') = u t u⁻¹ t⁻¹`
lies in `μ(GSpin(W'_x)) ∩ T_x`, the scalars, so `P(t)` commutes with `P(u)` and `t` commutes with
`u` (`commute_of_commute_specP_of_fixes`, Steinberg's criterion); hence `g' y' = y' g'`.
For `⊇`, `T_u` is commutative and contains `x`, so `T_u ⊆ T_x`. -/
theorem torusOf_fixMap_mul_gen
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (y' : ↥(GSpin (d.restrictFix x hx).QW)) {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    (hfu : fixedSub u = fixedSub x) (huΓ : d.IsGammaElt u)
    (hcent : ∀ g : ↥(GSpin d.QW),
      g * (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) =
        (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) * g → g * x = x * g) :
    d.torusOf (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) =
      ((d.restrictFix x hx).torusOf y').map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg)
        ⊔ d.torusOf u := by
  set μ := GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg
  have hinj : Function.Injective μ := GSpin.map_injective _ _
  -- `T_u ⊆ T_x`
  have hTu : ∀ t ∈ d.torusOf u, t ∈ d.torusOf x := by
    intro t ht
    have hxu : x ∈ d.torusOf u := ⟨Subgroup.mem_centralizer_singleton_iff.mpr
      (Subgroup.mem_centralizer_singleton_iff.mp hu.1).symm, fun v hv => by
        rw [hfu] at hv; exact (_root_.GSpinGGP.mem_fixedSub_iff x v).mp hv⟩
    refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr (huΓ.2.1 t ht x hxu).symm.eq.symm, ?_⟩
    rw [← hfu]
    exact ht.2
  apply le_antisymm
  · rintro g ⟨hg1, hg2⟩
    have hgy := Subgroup.mem_centralizer_singleton_iff.mp hg1
    obtain ⟨g', t, ht, rfl⟩ := exists_map_mul_of_commute d.nondeg (d.fixIsoW x)
      (d.restrictFix x hx).nondeg hss d.fixIsoW_range (hcent _ hgy)
    have htc : ∀ h', Commute t (μ h') := d.commute_fixMap_of_mem_torusOf hx ht
    have huc : ∀ h', Commute u (μ h') := d.commute_fixMap_of_mem_torusOf hx hu
    -- `μ(g' y') (t u) = μ(y' g') (u t)`
    have e : μ (g' * y') * (t * u) = μ (y' * g') * (u * t) := by
      have e0 : μ g' * t * (μ y' * u) = μ y' * u * (μ g' * t) := hgy
      have e1 : μ g' * t * (μ y' * u) = μ (g' * y') * (t * u) := by
        rw [map_mul, mul_assoc, ← mul_assoc t, (htc y').eq]; simp only [mul_assoc]
      have e2 : μ y' * u * (μ g' * t) = μ (y' * g') * (u * t) := by
        rw [map_mul, mul_assoc, ← mul_assoc u, (huc g').eq]; simp only [mul_assoc]
      rw [← e1, ← e2, e0]
    -- the commutator is a scalar
    have hk : μ ((y' * g')⁻¹ * (g' * y')) = u * t * (t * u)⁻¹ := by
      rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e, mul_assoc,
        mul_inv_cancel, mul_one]
    have hkT : μ ((y' * g')⁻¹ * (g' * y')) ∈ d.torusOf x := by
      rw [hk]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hu ht)
        (Subgroup.inv_mem _ (Subgroup.mul_mem _ ht hu))
    obtain ⟨c, hc⟩ := d.exists_eq_scalarGSpin_of_fixMap_mem_torusOf hx _ hkT
    -- `t` commutes with `u`
    have hut : u * t * (t * u)⁻¹ = scalarGSpin d.QW c := by
      rw [← hk, hc, map_scalarGSpin]
    have htu : Commute t u := by
      refine commute_of_commute_specP_of_fixes d.nondeg u huΓ.1 ?_ fun v hv => ?_
      · have h' : u * t = scalarGSpin d.QW c * (t * u) := by
          rw [← hut, inv_mul_cancel_right]
        show specP d.QW t * specP d.QW u = specP d.QW u * specP d.QW t
        rw [← map_mul, ← map_mul, h', map_mul (specP d.QW) (scalarGSpin d.QW c),
          specP_scalarGSpin_eq_one, one_mul]
      · rw [hfu] at hv
        exact ht.2 v hv
    have hc1 : scalarGSpin d.QW c = 1 := by
      rw [← hut, htu.eq, mul_inv_cancel]
    have hcomm : g' * y' = y' * g' := by
      have h1 : μ ((y' * g')⁻¹ * (g' * y')) = 1 := by rw [hc, map_scalarGSpin, hc1]
      rw [← map_one μ] at h1
      have := hinj h1
      rw [inv_mul_eq_one] at this
      exact this.symm
    have hfix : g' ∈ fixerOf _ (fixedSub y') := fun w hw => by
      have h := hg2 _ (d.fixIsoW_mem_fixedSub_fixMap_mul hx y' hu hw)
      rw [specP_mul_apply, ht.2 _ (d.fixIsoW_mem x w), specP_map_apply] at h
      exact d.fixIsoW_injective x h
    refine Subgroup.mul_mem _
      (Subgroup.mem_sup_left ⟨g', ⟨Subgroup.mem_centralizer_singleton_iff.mpr hcomm, hfix⟩, rfl⟩)
      (Subgroup.mem_sup_right ⟨Subgroup.mem_centralizer_singleton_iff.mpr htu.symm.eq.symm, ?_⟩)
    rw [hfu]
    exact ht.2
  · refine sup_le ?_ ?_
    · rintro _ ⟨g', ⟨hg1, hg2⟩, rfl⟩
      have hg' := Subgroup.mem_centralizer_singleton_iff.mp hg1
      refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr ?_, fun v hv => ?_⟩
      · exact (hg'.map μ).mul_right (d.commute_fixMap_of_mem_torusOf hx hu g').symm
      · obtain ⟨w, hw, rfl⟩ := d.exists_eq_fixIsoW_of_mem_fixedSub_fixMap_mul hx y' hu hfu hv
        rw [specP_map_apply, hg2 w hw]
    · intro t ht
      have htx := hTu t ht
      refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr ?_, fun v hv => ?_⟩
      · exact (d.commute_fixMap_of_mem_torusOf hx htx y').mul_right
          (Subgroup.mem_centralizer_singleton_iff.mp ht.1)
      · obtain ⟨w, -, rfl⟩ := d.exists_eq_fixIsoW_of_mem_fixedSub_fixMap_mul hx y' hu hfu hv
        exact htx.2 _ (d.fixIsoW_mem x w)

/-- The condition `G_y ⊆ G_x` on `G = GSpin(W) × GSpin(V)` (along `diag`) implies it on
`GSpin(W)`, as `torusOf_fixMap_mul_gen` takes it. -/
theorem commute_of_commute_diag {y : ↥(GSpin d.QW)}
    (h : ∀ g : ↥d.G, g * d.diag y = d.diag y * g → g * d.diag x = d.diag x * g)
    (g : ↥(GSpin d.QW)) (hg : g * y = y * g) : g * x = x * g := by
  have := h (d.diag g) (by rw [← map_mul, ← map_mul, hg])
  rw [← map_mul, ← map_mul] at this
  simpa [diag, fst_pair] using congrArg d.fst this

end GGPData

end TorusGen

/-! ## 6. Saturation by the scalars -/

section Saturation

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-- A `χ`-equivariant quasi-character is invariant under `A_{G,H}(F)` (on which `χ` is trivial,
Thesis §7.1): `θ(g · diag(c)) = θ(g)` for `g ∈ G_reg(F)` and `c ∈ F^×`. -/
theorem qc_mul_diag_scalarGSpin {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    {g : ↥d.G} (hg : g ∈ regularSet d.G d.lie) (c : Fˣ) :
    θ (g * d.diag (scalarGSpin d.QW c)) = θ g := by
  have hAGH : d.diag (scalarGSpin d.QW c) ∈ d.AGH := ⟨c, rfl⟩
  have hAG := d.AGH_le_AG hAGH
  have hcomm : g * d.diag (scalarGSpin d.QW c) = d.diag (scalarGSpin d.QW c) * g :=
    (Subgroup.mem_center_iff.mp (d.AG_le_center hAG) g)
  rw [hcomm]
  have := hθ.2 ⟨_, hAG⟩ g hg
  rw [χ.trivial_AGH _ hAGH, inv_one] at this
  simpa using this

variable {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- **The descended function only depends on `u` modulo the scalars** (Thesis §6.5, proof of
Lemma 6.5.4 = BP Lemma 11.1.1, p. 236; the integral there is over `T_x(F)/A_{G,H}(F)`):
`θ(ι(g') · diag(u c)) = θ(ι(g') · diag(u))` at regular points, since `diag(c) ∈ A_{G,H}(F)`. -/
theorem descended_mul_scalar {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    (u : ↥(GSpin d.QW)) (c : Fˣ) (g' : ↥(d.restrictFix x hx).G)
    (hg : d.fixEmbed hx g' * d.diag u ∈ regularSet d.G d.lie) :
    θ (d.fixEmbed hx g' * d.diag (u * scalarGSpin d.QW c)) =
      θ (d.fixEmbed hx g' * d.diag u) := by
  rw [map_mul, ← mul_assoc]
  exact d.qc_mul_diag_scalarGSpin hθ hg c

end GGPData

end Saturation

end GSpinGGP
