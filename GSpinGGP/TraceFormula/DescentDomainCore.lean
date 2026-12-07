/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DescentTwist
import GSpinGGP.GGP.FixWeylDisc
import GSpinGGP.TraceFormula.WeightedOrbital

/-!
# Rigidity and transport on the descent domain

For `x ∈ GSpin(W)` semisimple, the domains `U ⊆ GSpin(W)` (`exists_isClosed_centralizerDomain_torusOf`)
and `ω' ⊆ G'_x` (`exists_twistStable_invariantClopen`) can be chosen so that for `u ∈ U ∩ T_x` and
`diag'(y') ∈ ω'`: the conjugates of `μ(y') u` that are again of this form modulo scalars arise from
`g` with `g x g⁻¹ = ± x`; the centralizer of `diag(μ(y') u)` in `G` lies in that of `diag x`; and
`D^G(μ(y') u) = D^{G'_x}(y') D^G(u)`.  Thesis Prop 12.1.1(i), (12.1.6)–(12.1.7); BP Astérisque 418,
§11.2, (11.2.10)–(11.2.11), pp. 242–243.

When `W'_x` is a hyperbolic plane, `A_{G'_x}` contains all of `GSpin(W'_x)`, so the condition
`diag'(y') ∈ ω'` constrains `y'` only through its image in `GSpin(V'_x)`; there `y'` is recovered
modulo scalars from `tr P_{V'_x}(y')` (`exists_nhds_incl_conj_of_isHypPlane`).
-/

noncomputable section

open Filter Topology CliffordAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F)

/-- **No element centralizing `t` near `x` sends `x` to `-x`.**  With `s = x⁻¹ t` and
`τ(a) = tr(left multiplication by a on C(W))`: `g s g⁻¹ = -s` would give `τ(s) = -τ(s)`, while
`τ(s)` is near `τ(1) = dim C(W) ≠ 0`. -/
theorem exists_nhds_not_conj_neg (x : ↥(GSpin d.QW)) :
    ∃ N ∈ 𝓝 x, ∀ t ∈ N, ∀ g : ↥(GSpin d.QW), g * t * g⁻¹ = t →
      g * x * g⁻¹ ≠ x * scalarGSpin d.QW (-1) := by
  set L : CliffordAlgebra d.QW →ₗ[F] F :=
    (LinearMap.trace F (CliffordAlgebra d.QW)) ∘ₗ (LinearMap.mul F (CliffordAlgebra d.QW)) with hL
  have hLc : Continuous L := IsModuleTopology.continuous_of_linearMap L
  have hmul : ∀ a : CliffordAlgebra d.QW, L a =
      LinearMap.trace F (CliffordAlgebra d.QW) (LinearMap.mulLeft F a) := fun _ => rfl
  have hLcomm : ∀ a b : CliffordAlgebra d.QW, L (a * b) = L (b * a) := fun a b => by
    rw [hmul, hmul, LinearMap.mulLeft_mul, LinearMap.mulLeft_mul]
    exact LinearMap.trace_mul_comm _ _ _
  set f : ↥(GSpin d.QW) → F := fun t =>
    L (((x⁻¹ * t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) with hf
  have hfc : Continuous f :=
    hLc.comp (Units.continuous_val.comp (continuous_subtypeVal.comp
      (continuous_const.mul continuous_id)))
  have hfx : f x ≠ 0 := by
    simp only [hf, inv_mul_cancel, OneMemClass.coe_one, Units.val_one]
    rw [hmul, LinearMap.mulLeft_one, LinearMap.trace_id]
    exact cast_finrank_cliffordAlgebra_ne_zero d.QW
  refine ⟨f ⁻¹' {0}ᶜ, hfc.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hfx),
    fun t ht g hgt hgx => ht ?_⟩
  set s := x⁻¹ * t with hsdef
  have hs : g * s * g⁻¹ = scalarGSpin d.QW (-1) * s := by
    have e : g * s * g⁻¹ = (g * x * g⁻¹)⁻¹ * (g * t * g⁻¹) := by rw [hsdef]; group
    rw [e, hgt, hgx, mul_inv_rev, ← map_inv]
    simp [hsdef, mul_assoc]
  have h1 : L (((g * s * g⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      L (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
    rw [hLcomm, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have h2 : L (((scalarGSpin d.QW (-1) * s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
      CliffordAlgebra d.QW) =
      - L (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
    simp only [Subgroup.coe_mul, Units.val_mul, scalarGSpin, MonoidHom.coe_mk, OneHom.coe_mk,
      Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_neg, Units.val_one,
      map_neg, map_one, neg_mul, one_mul, map_neg]
  rw [hs, h2] at h1
  change L (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = 0
  exact self_eq_neg.mp h1.symm |> fun h => by simpa using h

/-- `tr P_V(incl y) = tr P_W(y) + dim Z`: `incl y` acts by `P(y)` on `W` and trivially on `Z`. -/
theorem trace_specP_incl (y : ↥(GSpin d.QW)) :
    LinearMap.trace F d.V (specP d.QV (d.incl y) : d.V →ₗ[F] d.V) =
      LinearMap.trace F (Fin d.m → F) (specP d.QW y : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) +
        Module.finrank F d.Z := by
  have e : (specP d.QV (d.incl y) : d.V →ₗ[F] d.V) =
      (specP d.QW y : (Fin d.m → F) →ₗ[F] (Fin d.m → F)).prodMap LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨w, z⟩
    have h : ((w, z) : d.V) = (w, 0) + (0, z) := by simp
    rw [LinearEquiv.coe_coe, h, map_add, specP_incl_inl, specP_incl_inr]
    simp
  rw [e, LinearMap.trace_prodMap', LinearMap.trace_id]

variable [IsUltrametricDist F]

omit [LocalField F] in
/-- Ultrametric estimate: `‖t + t⁻¹ - 2‖ < min 1 δ²` forces `‖t - 1‖ < δ`, since
`(t - 1)² = t (t + t⁻¹ - 2)` and `‖t‖ ≠ 1` would give `‖t + t⁻¹ - 2‖ > 1`. -/
theorem norm_sub_one_lt_of_norm_add_inv_sub_two_lt {t : F} (ht : t ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (h : ‖t + t⁻¹ - 2‖ < min 1 (δ ^ 2)) : ‖t - 1‖ < δ := by
  set ε := t + t⁻¹ - 2 with hε
  have key : (t - 1) ^ 2 = t * ε := by
    rw [hε]; field_simp; ring
  have hn : ‖t - 1‖ ^ 2 = ‖t‖ * ‖ε‖ := by rw [← norm_pow, key, norm_mul]
  have h1 : ‖ε‖ < 1 := lt_of_lt_of_le h (min_le_left _ _)
  have h2 : ‖ε‖ < δ ^ 2 := lt_of_lt_of_le h (min_le_right _ _)
  have htn : ‖t‖ = 1 := by
    by_contra hne
    have hm : ‖t - 1‖ = max ‖t‖ 1 := by
      have := IsUltrametricDist.norm_sub_eq_max_of_norm_sub_ne_norm_sub t 0 1
        (by simpa using hne)
      simpa using this
    have htpos : 0 < ‖t‖ := norm_pos_iff.2 ht
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right hlt.le] at hm
      rw [hm] at hn
      nlinarith [norm_nonneg ε]
    · rw [max_eq_left hgt.le] at hm
      rw [hm] at hn
      nlinarith [norm_nonneg ε]
  rw [htn, one_mul] at hn
  have : ‖t - 1‖ ^ 2 < δ ^ 2 := by rw [hn]; exact h2
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le this

/-- **`GSpin` of a hyperbolic plane modulo scalars, seen from `GSpin(V)`.**  For `W` a hyperbolic
plane and `A` a neighbourhood of `1` in `GSpin(W)` there is a neighbourhood `M` of `1` in
`GSpin(V)` such that if `incl y` is conjugate into `F^× M`, then `y ∈ F^× A`.  Proof:
`y` acts on a hyperbolic pair `f, f'` of `W` by `t⁻¹, t`, so `y = c h(t)` with
`h(t) = f f' + t f' f` (`hypGSpin`, `ker_specP`); `tr P_V(incl y) = t + t⁻¹ + dim Z` is invariant
under conjugation and scalars, and `t + t⁻¹` near `2` forces `t` near `1`. -/
theorem exists_nhds_incl_conj_of_isHypPlane (hW : IsHypPlane d.QW)
    {A : Set ↥(GSpin d.QW)} (hA : A ∈ 𝓝 (1 : ↥(GSpin d.QW))) :
    ∃ M ∈ 𝓝 (1 : ↥(GSpin d.QV)), ∀ (y : ↥(GSpin d.QW)) (c : Fˣ) (b : ↥(GSpin d.QV)),
      (scalarGSpin d.QV c)⁻¹ * (b * d.incl y * b⁻¹) ∈ M →
        ∃ (c' : Fˣ) (z : ↥(GSpin d.QW)), z ∈ A ∧ y = scalarGSpin d.QW c' * z := by
  classical
  -- a hyperbolic pair `f, f'` of `W`
  obtain ⟨U, hU, hdim⟩ := exists_wittIndex d.QW
  rw [hW.2.2] at hdim
  obtain ⟨f, hfU, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U) fun h => by
    rw [h, finrank_bot] at hdim; exact zero_ne_one hdim
  have hf : d.QW f = 0 := hU f hfU
  obtain ⟨f', hf', hp⟩ := exists_hyperbolicPair_of_isotropic d.nondeg hf0 hf
  have hp' : QuadraticMap.polar d.QW f' f = 1 := by rw [QuadraticMap.polar_comm]; exact hp
  have hff : QuadraticMap.polar d.QW f f = 0 := by
    rw [QuadraticMap.polar_self, hf, smul_zero]
  have hff' : QuadraticMap.polar d.QW f' f' = 0 := by
    rw [QuadraticMap.polar_self, hf', smul_zero]
  have hli := linearIndependent_hyperbolicPair hf hf' hp
  let bW := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hW.1])
  have hb0 : bW 0 = f := by simp [bW]
  have hb1 : bW 1 = f' := by simp [bW]
  -- the torus `h(t)`
  set h := hypGSpin hf hf' hp with hh
  have hhc : Continuous h := by
    apply Continuous.subtype_mk
    rw [Units.continuous_iff]
    constructor
    · exact continuous_const.add ((Units.continuous_val : Continuous fun u : Fˣ => (u : F)).smul
        (continuous_const (y := ι d.QW f' * ι d.QW f)))
    · change Continuous fun t : Fˣ =>
        ι d.QW f * ι d.QW f' + ((t⁻¹ : Fˣ) : F) • (ι d.QW f' * ι d.QW f)
      exact continuous_const.add
        ((Units.continuous_coe_inv : Continuous fun u : Fˣ => ((u⁻¹ : Fˣ) : F)).smul
          (continuous_const (y := ι d.QW f' * ι d.QW f)))
  have hh1 : h 1 = 1 := by
    apply Subtype.ext; apply Units.ext
    change ι d.QW f * ι d.QW f' + ((1 : Fˣ) : F) • (ι d.QW f' * ι d.QW f) = 1
    rw [Units.val_one, one_smul]
    exact (ι_hyperbolicPair_idempotents hf hf' hp).1
  have hS : h ⁻¹' A ∈ 𝓝 (1 : Fˣ) := hhc.continuousAt.preimage_mem_nhds (by rw [hh1]; exact hA)
  rw [Units.isEmbedding_val₀.nhds_eq_comap, Units.val_one] at hS
  obtain ⟨T, hT, hTS⟩ := hS
  obtain ⟨δ, hδ, hδT⟩ := Metric.mem_nhds_iff.1 hT
  -- the trace of `P_V`
  set τ : ↥(GSpin d.QV) → F := fun n => LinearMap.trace F d.V (specP d.QV n : d.V →ₗ[F] d.V)
    with hτ
  have hτc : Continuous τ := by
    let bV := Module.finBasis F d.V
    have e : τ = fun n => ∑ i, bV.coord i (specP d.QV n (bV i)) := by
      funext n
      rw [hτ]
      simp only [LinearMap.trace_eq_matrix_trace F bV, Matrix.trace, Matrix.diag,
        LinearMap.toMatrix_apply, Module.Basis.coord_apply, LinearEquiv.coe_coe]
    rw [e]
    exact continuous_finsetSum _ fun i _ =>
      (IsModuleTopology.continuous_of_linearMap (bV.coord i)).comp
        (continuous_specP_apply continuous_id _)
  have hτinv : ∀ (n : ↥(GSpin d.QV)) (c : Fˣ) (b : ↥(GSpin d.QV)),
      τ ((scalarGSpin d.QV c)⁻¹ * (b * n * b⁻¹)) = τ n := by
    intro n c b
    simp only [hτ, map_mul, map_inv, specP_scalarGSpin_eq_one, inv_one, one_mul]
    rw [LinearEquiv.coe_toLinearMap_mul, LinearEquiv.coe_toLinearMap_mul,
      LinearMap.trace_mul_comm, ← mul_assoc, ← LinearEquiv.coe_toLinearMap_mul,
      inv_mul_cancel]
    simp [← Module.End.one_eq_id]
  set r : ℝ := min 1 (δ ^ 2) with hr
  have hr0 : 0 < r := lt_min one_pos (pow_pos hδ 2)
  refine ⟨{n | ‖τ n - τ 1‖ < r},
    (isOpen_lt (continuous_norm.comp (hτc.sub continuous_const)) continuous_const).mem_nhds
      (by change ‖τ 1 - τ 1‖ < r; rw [sub_self, norm_zero]; exact hr0), fun y c b hyM => ?_⟩
  -- `y` acts on `f, f'` by `t⁻¹, t`
  have hdimW : Module.finrank F (Fin d.m → F) = 2 := hW.1
  obtain ⟨t, ht1, ht2⟩ := exists_smul_of_isometry_det_one hdimW hf hf' hp
    (specP d.QW y : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) (specP_isometry y) (det_specP y)
  -- `y = c' h(t)`
  have hPy : specP d.QW y = specP d.QW (h t) := by
    apply LinearEquiv.toLinearMap_injective
    apply bW.ext
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, hb0, LinearEquiv.coe_coe]
      rw [show specP d.QW y f = _ from ht1, hh, specP_hypGSpin, hp', hff]
      simp only [one_smul, zero_smul, smul_zero, add_zero]
      module
    · simp only [Fin.mk_one, hb1, LinearEquiv.coe_coe]
      rw [show specP d.QW y f' = _ from ht2, hh, specP_hypGSpin, hff', hp]
      simp only [one_smul, zero_smul, smul_zero, add_zero]
      module
  have hker : y * (h t)⁻¹ ∈ (scalarGSpin d.QW).range := by
    rw [← ker_specP d.nondeg, MonoidHom.mem_ker, map_mul, map_inv, hPy, mul_inv_cancel]
  obtain ⟨c', hc'⟩ := hker
  refine ⟨c', h t, hTS (hδT ?_), ?_⟩
  · -- `t` is near `1`
    have htr : τ (d.incl y) - τ 1 = (t : F) + ((t : F))⁻¹ - 2 := by
      have e1 : τ (d.incl y) = ((t⁻¹ : Fˣ) : F) + (t : F) + Module.finrank F d.Z := by
        rw [hτ]
        simp only
        rw [trace_specP_incl, LinearMap.trace_eq_matrix_trace F bW, Matrix.trace_fin_two]
        simp only [LinearMap.toMatrix_apply, hb0, hb1, ht1, ht2,
          map_smul]
        rw [show f = bW 0 from hb0.symm, show f' = bW 1 from hb1.symm]
        simp [Module.Basis.repr_self]
      have e2 : τ 1 = 2 + Module.finrank F d.Z := by
        have e3 : Module.finrank F d.V = Module.finrank F (Fin d.m → F) + Module.finrank F d.Z :=
          Module.finrank_prod
        simp [hτ, ← Module.End.one_eq_id, e3, hdimW]
      rw [e1, e2, Units.val_inv_eq_inv_val]; ring
    have hlt : ‖(t : F) + ((t : F))⁻¹ - 2‖ < r := by
      rw [← htr, ← hτinv (d.incl y) c b]; exact hyM
    rw [Metric.mem_ball, dist_eq_norm]
    exact norm_sub_one_lt_of_norm_add_inv_sub_two_lt t.ne_zero hδ hlt
  · rw [hc', mul_assoc, inv_mul_cancel, mul_one]


omit [IsUltrametricDist F] in
/-- **`G_y ⊆ G_x` is transported by conjugation by `Z(x)` and the scalars**: if
`t = m⁻¹ (y c⁻¹) m` with `m x = x m`, and every `g ∈ G` commuting with `diag t` commutes with
`diag x`, then every `g ∈ G` commuting with `diag y` commutes with `diag x` (`diag c` is central). -/
theorem commute_diag_of_conj {x m t y : ↥(GSpin d.QW)} {c : Fˣ} (hm : m * x = x * m)
    (key : t = m⁻¹ * (y * scalarGSpin d.QW c⁻¹) * m)
    (ht : ∀ g : ↥d.G, g * d.diag t = d.diag t * g → g * d.diag x = d.diag x * g)
    (g : ↥d.G) (hg : g * d.diag y = d.diag y * g) : g * d.diag x = d.diag x * g := by
  have hsc : ∀ h : ↥d.G, h * d.diag (scalarGSpin d.QW c⁻¹) =
      d.diag (scalarGSpin d.QW c⁻¹) * h := fun h =>
    Subgroup.mem_center_iff.mp (d.AG_le_center (d.AGH_le_AG ⟨c⁻¹, rfl⟩)) h
  have hX : d.diag m * d.diag x * (d.diag m)⁻¹ = d.diag x := by
    rw [← map_inv, ← map_mul, ← map_mul, hm, mul_assoc, mul_inv_cancel, mul_one]
  have htD : d.diag t =
      (d.diag m)⁻¹ * (d.diag y * d.diag (scalarGSpin d.QW c⁻¹)) * d.diag m := by
    rw [key, map_mul, map_mul, map_inv, map_mul (d.diag) y]
  generalize d.diag m = D at hX htD
  generalize d.diag y = P at hg htD
  generalize d.diag (scalarGSpin d.QW c⁻¹) = C at hsc htD
  have hg' : (D⁻¹ * g * D) * d.diag t = d.diag t * (D⁻¹ * g * D) := by
    rw [htD]
    calc D⁻¹ * g * D * (D⁻¹ * (P * C) * D) = D⁻¹ * (g * P) * C * D := by group
      _ = D⁻¹ * P * (g * C) * D := by rw [hg]; group
      _ = _ := by rw [hsc]; group
  have h2 := ht _ hg'
  calc g * d.diag x = (D * (D⁻¹ * g * D) * D⁻¹) * (D * d.diag x * D⁻¹) := by
        rw [hX]; group
    _ = D * ((D⁻¹ * g * D) * d.diag x) * D⁻¹ := by group
    _ = D * (d.diag x * (D⁻¹ * g * D)) * D⁻¹ := by rw [h2]
    _ = (D * d.diag x * D⁻¹) * (D * (D⁻¹ * g * D) * D⁻¹) := by group
    _ = d.diag x * g := by rw [hX]; group

-- one proof assembling the reductions below (many `group` identities); it needs about twice the
-- default budget
set_option maxHeartbeats 400000 in
theorem exists_descentDomain_core {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (hW : ¬ IsHypPlane d.QW)
    {N : Set ↥(GSpin d.QW)} (hN : N ∈ 𝓝 x) {N' : Set ↥(d.restrictFix x hx).G}
    (hN' : N' ∈ 𝓝 (1 : ↥(d.restrictFix x hx).G)) :
    ∃ (ω' : Set ↥(d.restrictFix x hx).G) (U : Set ↥(GSpin d.QW)),
      IsInvariantClopen (d.restrictFix x hx) ω' ∧ (1 : ↥(d.restrictFix x hx).G) ∈ ω' ∧
      x ∈ U ∧ IsClosed U ∧ IsOpen (Subtype.val ⁻¹' U : Set ↥(Subgroup.centralizer {x})) ∧
      IsOpen (Subtype.val ⁻¹' U : Set ↥(d.torusOf x)) ∧
      (∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U) ∧
      (∀ g : ↥(GSpin d.QW), (g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin d.QW (-1)) →
        ∀ u ∈ U, g * u * g⁻¹ ∈ U) ∧
      (∀ u ∈ U, u ∈ d.torusOf x → fixedSub u = fixedSub x ∧ deltaGGP d u = deltaGGP d x) ∧
      -- rigidity
      (∀ (y'₁ y'₂ : ↥(GSpin (d.restrictFix x hx).QW)) (u₁ u₂ : ↥(GSpin d.QW)),
        u₁ ∈ U → u₁ ∈ d.torusOf x → (d.restrictFix x hx).diag y'₁ ∈ ω' →
        u₂ ∈ U → u₂ ∈ d.torusOf x → (d.restrictFix x hx).diag y'₂ ∈ ω' →
        ∀ (g : ↥(GSpin d.QW)) (c : Fˣ),
          g * (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₁ * u₁) * g⁻¹ =
            GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₂ * u₂ * scalarGSpin d.QW c →
          g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin d.QW (-1)) ∧
      -- twist stability of ω'
      (∀ g : ↥(GSpin d.QW), (g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin d.QW (-1)) →
        ∀ y'₁ y'₂ : ↥(GSpin (d.restrictFix x hx).QW),
          g * GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₁ * g⁻¹ =
            GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₂ →
          (d.restrictFix x hx).diag y'₁ ∈ ω' → (d.restrictFix x hx).diag y'₂ ∈ ω') ∧
      -- transport
      (∀ (y' : ↥(GSpin (d.restrictFix x hx).QW)) (u : ↥(GSpin d.QW)), u ∈ U → u ∈ d.torusOf x →
        (d.restrictFix x hx).diag y' ∈ ω' →
        (∀ g : ↥d.G,
          g * d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) =
            d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) * g →
          g * d.diag x = d.diag x * g) ∧
        weylDisc d.lie ((d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) :
            ↥d.G) : d.ambientˣ) =
          weylDisc (d.restrictFix x hx).lie (((d.restrictFix x hx).diag y' :
              ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) *
            weylDisc d.lie ((d.diag u : ↥d.G) : d.ambientˣ)) ∧
      -- smallness
      (∀ u ∈ U, u * x = x * u) ∧
      (∀ u ∈ U, ∃ (h k : ↥(GSpin d.QW)) (c : Fˣ), h * x = x * h ∧ k ∈ N ∧ k * x = x * k ∧
        (u ∈ d.torusOf x → k ∈ d.torusOf x) ∧ u = h * k * h⁻¹ * scalarGSpin d.QW c) ∧
      (∀ z ∈ ω', ∃ (a : ↥(d.restrictFix x hx).AG) (b : ↥(d.restrictFix x hx).G),
        (a : ↥(d.restrictFix x hx).G)⁻¹ * (b * z * b⁻¹) ∈ N') := by
  classical
  set μ := GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg with hμ
  have hcent : ∀ (c : Fˣ) (g : ↥(GSpin d.QW)), scalarGSpin d.QW c * g = g * scalarGSpin d.QW c :=
    fun c g => (scalarGSpin_commute d.QW c g).eq
  have hxT : x ∈ d.torusOf x := d.self_mem_torusOf x
  have hμs : ∀ c : Fˣ, μ (scalarGSpin _ c) = scalarGSpin d.QW c := fun c => map_scalarGSpin _ _ c
  have hμx : ∀ y, μ y * x = x * μ y := fun y => (d.commute_fixMap_of_mem_torusOf hx hxT y).eq.symm
  -- neighbourhoods of `x`
  obtain ⟨N₀, hN₀, hrig⟩ := d.exists_nhds_conj_eq_pm x hss
  obtain ⟨N₁, hN₁, hneg⟩ := d.exists_nhds_not_conj_neg x
  obtain ⟨U'w, hU'w, Uw, hUw, hweyl⟩ := d.exists_nhds_weylDisc_fixMap_mul hx hss
  obtain ⟨N₂, hN₂, hG₂⟩ := d.exists_nhds_centralizer_diag_le x hss
  have hprod : ∀ᶠ p in 𝓝 ((1 : ↥(GSpin (d.restrictFix x hx).QW)), x),
      μ p.1 * p.2 ∈ (N₀ ∩ N₁) ∩ N₂ := by
    have hc : Continuous fun p : ↥(GSpin (d.restrictFix x hx).QW) × ↥(GSpin d.QW) => μ p.1 * p.2 :=
      ((GSpin.continuous_map _ _).comp _root_.continuous_fst).mul _root_.continuous_snd
    have h1 : μ 1 * x = x := by rw [map_one, one_mul]
    exact hc.continuousAt.preimage_mem_nhds (by rw [h1]; exact inter_mem (inter_mem hN₀ hN₁) hN₂)
  obtain ⟨A, hA, B₁, hB₁, hAB₁⟩ := mem_nhds_prod_iff.1 hprod
  obtain ⟨B, hB, hBB₁, hBN⟩ : ∃ B ∈ 𝓝 x, B ⊆ B₁ ∧ B ⊆ N :=
    ⟨_, inter_mem hB₁ hN, Set.inter_subset_left, Set.inter_subset_right⟩
  have hAB : A ×ˢ B ⊆ _ := fun p hp => hAB₁ ⟨hp.1, hBB₁ hp.2⟩
  obtain ⟨U, hxU, hUcl, hUo, hUoT, hUsc, hUW1, hUfix, hUred⟩ :=
    d.exists_isClosed_centralizerDomain_torusOf hss hW (inter_mem hB hUw)
  -- when `W'_x` is a hyperbolic plane, the `GSpin(V'_x)` component controls `y'` modulo scalars
  obtain ⟨M, hM, hMp⟩ : ∃ M ∈ 𝓝 (1 : ↥(GSpin (d.restrictFix x hx).QV)),
      IsHypPlane (d.restrictFix x hx).QW → ∀ (y : ↥(GSpin (d.restrictFix x hx).QW)) (c : Fˣ)
        (b : ↥(GSpin (d.restrictFix x hx).QV)),
        (scalarGSpin _ c)⁻¹ * (b * (d.restrictFix x hx).incl y * b⁻¹) ∈ M →
          ∃ (c' : Fˣ) (z : ↥(GSpin (d.restrictFix x hx).QW)), z ∈ A ∩ U'w ∧
            y = scalarGSpin _ c' * z := by
    by_cases hW' : IsHypPlane (d.restrictFix x hx).QW
    · obtain ⟨M, hM, h⟩ :=
        (d.restrictFix x hx).exists_nhds_incl_conj_of_isHypPlane hW' (inter_mem hA hU'w)
      exact ⟨M, hM, fun _ => h⟩
    · exact ⟨Set.univ, univ_mem, fun h => absurd h hW'⟩
  have hN'c : (d.restrictFix x hx).fst ⁻¹' (A ∩ U'w) ∩ (d.restrictFix x hx).snd ⁻¹' M ∈
      𝓝 (1 : ↥(d.restrictFix x hx).G) :=
    inter_mem ((d.restrictFix x hx).continuous_fst.continuousAt.preimage_mem_nhds
      (by rw [map_one]; exact inter_mem hA hU'w))
      ((d.restrictFix x hx).continuous_snd.continuousAt.preimage_mem_nhds
      (by rw [map_one]; exact hM))
  obtain ⟨ω', hω'cl, h1ω', hsmall, htw⟩ :=
    d.exists_twistStable_invariantClopen hx (inter_mem hN'c hN')
  -- elements of `ω'` on the diagonal: `y' = b (c z) b⁻¹` with `z` near `1`
  have hRω : ∀ y', (d.restrictFix x hx).diag y' ∈ ω' → ∃ (b z : ↥(GSpin (d.restrictFix x hx).QW))
      (c : Fˣ), z ∈ A ∩ U'w ∧ y' = b * (scalarGSpin _ c * z) * b⁻¹ := by
    intro y' hy'
    obtain ⟨⟨a, ha⟩, b₀, hab⟩ := hsmall _ hy'
    obtain ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂⟩, rfl⟩ := Subgroup.mem_map.1 ha
    by_cases hW' : IsHypPlane (d.restrictFix x hx).QW
    · -- `W'_x` a hyperbolic plane: read `y'` off the `GSpin(V'_x)` component, `V'_x` not being
      -- a hyperbolic plane (`dim V'_x = 2 + dim Z ≥ 3`)
      have hV' : ¬ IsHypPlane (d.restrictFix x hx).QV := fun h => by
        have h1 := h.1
        have h2 := hW'.1
        simp only [GGPData.V, Module.finrank_prod, Module.finrank_fin_fun] at h1 h2
        omega
      change p₂ ∈ splitCentralGSpin _ at hp₂
      unfold splitCentralGSpin at hp₂
      simp only [hV', ↓reduceIte] at hp₂
      obtain ⟨c, rfl⟩ := hp₂
      have h := hab.1.2
      simp only [Set.mem_preimage, map_mul, map_inv] at h
      obtain ⟨c', z, hz, rfl⟩ := hMp hW' y' c _ h
      exact ⟨1, z, c', hz, by group⟩
    change p₁ ∈ splitCentralGSpin _ at hp₁
    unfold splitCentralGSpin at hp₁
    simp only [hW', ↓reduceIte] at hp₁
    obtain ⟨c, rfl⟩ := hp₁
    have hz : (scalarGSpin _ c)⁻¹ * ((d.restrictFix x hx).fst b₀ * y' *
        ((d.restrictFix x hx).fst b₀)⁻¹) ∈ A ∩ U'w := by
      have h := hab.1.1
      simp only [Set.mem_preimage, map_mul, map_inv] at h
      exact h
    refine ⟨((d.restrictFix x hx).fst b₀)⁻¹, _, c, hz, ?_⟩
    rw [← mul_assoc (scalarGSpin _ c), mul_inv_cancel, one_mul]
    group
  -- twisting by elements of `Z(x)`
  have hcommZ : ∀ h : ↥(GSpin d.QW), h * x = x * h → Commute (specP d.QW h) (specP d.QW x) :=
    fun h hh => by
      change specP d.QW h * specP d.QW x = specP d.QW x * specP d.QW h
      rw [← map_mul, ← map_mul, hh]
  have htwist : ∀ h : ↥(GSpin d.QW), h * x = x * h → ∀ y', (d.restrictFix x hx).diag y' ∈ ω' →
      ∃ y'', h * μ y' * h⁻¹ = μ y'' ∧ (d.restrictFix x hx).diag y'' ∈ ω' := by
    intro h hh y' hy'
    have hc := hcommZ h hh
    obtain ⟨y'', hy''⟩ := GSpin.exists_conj_map_eq d.nondeg (d.fixIsoW x)
      (d.restrictFix x hx).nondeg (g := h) (fun w => by
        obtain ⟨w', hw'⟩ := d.fixIsoW_surj x (mapsTo_fixedSub_of_commute hc _ (d.fixIsoW_mem x w))
        exact ⟨w', hw'.symm⟩) y'
    refine ⟨y'', hy'', htw h hc _ _ ?_ hy'⟩
    rw [d.fixEmbed_diag_eq hx, d.fixEmbed_diag_eq hx, ← hy'']
    simp only [map_mul, map_inv]
  -- reduction of `μ(y') u` to a point near `x`
  have hR : ∀ u ∈ U, u ∈ d.torusOf x → ∀ y', (d.restrictFix x hx).diag y' ∈ ω' →
      ∃ (m : ↥(GSpin d.QW)) (z : ↥(GSpin (d.restrictFix x hx).QW)) (k : ↥(GSpin d.QW)) (c : Fˣ),
        m * x = x * m ∧ z ∈ A ∩ U'w ∧ k ∈ B ∩ Uw ∧ k ∈ d.torusOf x ∧
        μ y' * u = m * (μ z * k) * m⁻¹ * scalarGSpin d.QW c := by
    intro u hu huT y' hy'
    obtain ⟨h, k, c₁, hh, hkN, -, hkT, hu'⟩ := hUred u hu
    have hkT := hkT huT
    have hhi : h⁻¹ * x = x * h⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hh, mul_assoc, mul_inv_cancel, mul_one]
    obtain ⟨y'', hy'', hy''ω⟩ := htwist h⁻¹ hhi y' hy'
    obtain ⟨b, z, c₂, hz, hyeq⟩ := hRω y'' hy''ω
    have hkb : (μ b)⁻¹ * k = k * (μ b)⁻¹ :=
      ((d.commute_fixMap_of_mem_torusOf hx hkT b).inv_right).eq.symm
    have hμy' : μ y' = h * (μ b * (scalarGSpin d.QW c₂ * μ z) * (μ b)⁻¹) * h⁻¹ := by
      have e : μ y' = h * (h⁻¹ * μ y' * h⁻¹⁻¹) * h⁻¹ := by group
      rw [e, hy'', hyeq, map_mul, map_mul, map_mul, map_inv, hμs]
    refine ⟨h * μ b, z, k, c₂ * c₁, ?_, hz, hkN, hkT, ?_⟩
    · rw [mul_assoc, hμx, ← mul_assoc, hh, mul_assoc]
    · rw [hμy', hu', map_mul]
      calc h * (μ b * (scalarGSpin d.QW c₂ * μ z) * (μ b)⁻¹) * h⁻¹ *
            (h * k * h⁻¹ * scalarGSpin d.QW c₁)
          = h * μ b * scalarGSpin d.QW c₂ * μ z * ((μ b)⁻¹ * k) * h⁻¹ * scalarGSpin d.QW c₁ := by
            group
        _ = h * μ b * (scalarGSpin d.QW c₂ * (μ z * k * (μ b)⁻¹ * h⁻¹)) *
              scalarGSpin d.QW c₁ := by rw [hkb]; group
        _ = h * μ b * ((μ z * k * (μ b)⁻¹ * h⁻¹) * scalarGSpin d.QW c₂) *
              scalarGSpin d.QW c₁ := by rw [hcent]
        _ = _ := by group
  -- the points `μ(z) k` near `x`
  have hnear : ∀ z k, z ∈ A ∩ U'w → k ∈ B ∩ Uw → k ∈ d.torusOf x →
      μ z * k ∈ N₀ ∩ N₁ ∧ (μ z * k) * x = x * (μ z * k) := fun z k hz hk hkT => by
    refine ⟨(hAB (Set.mk_mem_prod hz.1 hk.1)).1, ?_⟩
    have hkx : k * x = x * k := Subgroup.mem_centralizer_singleton_iff.mp hkT.1
    rw [mul_assoc, hkx, ← mul_assoc, hμx, mul_assoc]
  have hnear₂ : ∀ z k, z ∈ A ∩ U'w → k ∈ B ∩ Uw → μ z * k ∈ N₂ := fun z k hz hk =>
    (hAB (Set.mk_mem_prod hz.1 hk.1)).2
  have hcommPM : ∀ g : ↥(GSpin d.QW),
      (g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin d.QW (-1)) →
      Commute (specP d.QW g) (specP d.QW x) := fun g hg => by
    have hP : specP d.QW (g * x * g⁻¹) = specP d.QW x := by
      rcases hg with hg | hg <;> rw [hg]
      rw [map_mul, specP_scalarGSpin_eq_one, mul_one]
    rw [map_mul, map_mul, map_inv] at hP
    change specP d.QW g * specP d.QW x = specP d.QW x * specP d.QW g
    calc specP d.QW g * specP d.QW x
        = specP d.QW g * specP d.QW x * (specP d.QW g)⁻¹ * specP d.QW g := by group
      _ = specP d.QW x * specP d.QW g := by rw [hP]
  -- the Weyl discriminant at `μ(y') k`, `k` near `x`
  have hF0 : ∀ y', (d.restrictFix x hx).diag y' ∈ ω' → ∀ k ∈ B ∩ Uw, k ∈ d.torusOf x →
      weylDisc d.lie ((d.diag (μ y' * k) : ↥d.G) : d.ambientˣ) =
        weylDisc (d.restrictFix x hx).lie (((d.restrictFix x hx).diag y' :
            ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) *
          weylDisc d.lie ((d.diag k : ↥d.G) : d.ambientˣ) := by
    intro y' hy' k hk hkT
    obtain ⟨b, z, c, hz, hyeq⟩ := hRω y' hy'
    have hkb : (μ b)⁻¹ * k = k * (μ b)⁻¹ :=
      ((d.commute_fixMap_of_mem_torusOf hx hkT b).inv_right).eq.symm
    have e1 : μ y' * k = μ b * (scalarGSpin d.QW c * (μ z * k)) * (μ b)⁻¹ := by
      rw [hyeq, map_mul, map_mul, map_mul, map_inv, hμs, mul_assoc (μ b * _), hkb]
      group
    have e2 : (d.restrictFix x hx).diag y' = (d.restrictFix x hx).diag b *
        (d.restrictFix x hx).diag (scalarGSpin _ c * z) * ((d.restrictFix x hx).diag b)⁻¹ := by
      rw [hyeq, map_mul, map_mul, map_inv]
    rw [e1, map_mul, map_mul, map_inv, GGPData.weylDisc_conj, weylDisc_diag_scalar_mul,
      hweyl z hz.2 k hk.2 hkT, e2, GGPData.weylDisc_conj, weylDisc_diag_scalar_mul]
  have hxBU : x ∈ B ∩ Uw := ⟨mem_of_mem_nhds hB, mem_of_mem_nhds hUw⟩
  refine ⟨ω', U, hω'cl, h1ω', hxU, hUcl, hUo, hUoT, hUsc, hUW1, hUfix, ?_, ?_, ?_, ?_,
    fun u hu => ?_, fun z hz => ?_⟩
  · -- rigidity
    intro y₁ y₂ u₁ u₂ hu₁ hu₁T hy₁ hu₂ hu₂T hy₂ g c hg
    obtain ⟨m₁, z₁, k₁, c₁, hm₁, hz₁, hk₁, hk₁T, he₁⟩ := hR u₁ hu₁ hu₁T y₁ hy₁
    obtain ⟨m₂, z₂, k₂, c₂, hm₂, hz₂, hk₂, hk₂T, he₂⟩ := hR u₂ hu₂ hu₂T y₂ hy₂
    obtain ⟨ht₁, hc₁⟩ := hnear z₁ k₁ hz₁ hk₁ hk₁T
    obtain ⟨ht₂, hc₂⟩ := hnear z₂ k₂ hz₂ hk₂ hk₂T
    set t₁ := μ z₁ * k₁
    set t₂ := μ z₂ * k₂
    have key : m₁ * t₁ * m₁⁻¹ = μ y₁ * u₁ * scalarGSpin d.QW c₁⁻¹ := by
      rw [he₁, map_inv]; group
    have hG : (m₂⁻¹ * g * m₁) * t₁ * (m₂⁻¹ * g * m₁)⁻¹ = t₂ * scalarGSpin d.QW (c₂ * c * c₁⁻¹) := by
      calc (m₂⁻¹ * g * m₁) * t₁ * (m₂⁻¹ * g * m₁)⁻¹
          = m₂⁻¹ * (g * (m₁ * t₁ * m₁⁻¹) * g⁻¹) * m₂ := by group
        _ = m₂⁻¹ * (g * (μ y₁ * u₁) * (scalarGSpin d.QW c₁⁻¹ * g⁻¹)) * m₂ := by rw [key]; group
        _ = m₂⁻¹ * (g * (μ y₁ * u₁) * g⁻¹) * (scalarGSpin d.QW c₁⁻¹ * m₂) := by
            rw [hcent]; group
        _ = m₂⁻¹ * (g * (μ y₁ * u₁) * g⁻¹) * (m₂ * scalarGSpin d.QW c₁⁻¹) := by rw [hcent]
        _ = t₂ * (m₂⁻¹ * (scalarGSpin d.QW (c₂ * c) * m₂)) * scalarGSpin d.QW c₁⁻¹ := by
            rw [hg, he₂, map_mul]; group
        _ = t₂ * scalarGSpin d.QW (c₂ * c * c₁⁻¹) := by
            rw [hcent, map_mul (scalarGSpin d.QW) (c₂ * c)]; group
    have hm₁' : m₁ * x * m₁⁻¹ = x := by rw [hm₁, mul_assoc, mul_inv_cancel, mul_one]
    have hm₂' : m₂ * x * m₂⁻¹ = x := by rw [hm₂, mul_assoc, mul_inv_cancel, mul_one]
    have hgx : g * x * g⁻¹ = m₂ * ((m₂⁻¹ * g * m₁) * x * (m₂⁻¹ * g * m₁)⁻¹) * m₂⁻¹ := by
      calc g * x * g⁻¹ = m₂ * (m₂⁻¹ * g * (m₁ * x * m₁⁻¹) * g⁻¹ * m₂) * m₂⁻¹ := by
            rw [hm₁']; group
        _ = _ := by group
    rcases hrig t₁ ht₁.1 t₂ ht₂.1 hc₁ hc₂ _ _ hG with h | h
    · left; rw [hgx, h, hm₂']
    · right
      rw [hgx, h]
      calc m₂ * (x * scalarGSpin d.QW (-1)) * m₂⁻¹
          = m₂ * x * (scalarGSpin d.QW (-1) * m₂⁻¹) := by group
        _ = m₂ * x * m₂⁻¹ * scalarGSpin d.QW (-1) := by rw [hcent]; group
        _ = x * scalarGSpin d.QW (-1) := by rw [hm₂']
  · -- twist stability
    intro g hg y₁ y₂ hy hy₁
    refine htw g (hcommPM g hg) _ _ ?_ hy₁
    rw [d.fixEmbed_diag_eq hx, d.fixEmbed_diag_eq hx, ← hy, map_mul, map_mul, map_inv]
  · -- transport
    intro y' u hu huT hy'
    refine ⟨fun g hgc => ?_, ?_⟩
    · obtain ⟨m, z, k, c, hm, hz, hk, hkT, he⟩ := hR u hu huT y' hy'
      obtain ⟨ht, hc⟩ := hnear z k hz hk hkT
      set t := μ z * k
      have key : t = m⁻¹ * (μ y' * u * scalarGSpin d.QW c⁻¹) * m := by
        rw [he, map_inv]; group
      exact d.commute_diag_of_conj hm key (hG₂ t (hnear₂ z k hz hk) hc) g hgc
    · obtain ⟨h, k, c₁, hh, hkN, -, hkT, hu'⟩ := hUred u hu
      have hkT := hkT huT
      have hhi : h⁻¹ * x = x * h⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hh, mul_assoc, mul_inv_cancel, mul_one]
      obtain ⟨y'', hy'', hy''ω⟩ := htwist h⁻¹ hhi y' hy'
      have hμy' : μ y' = h * μ y'' * h⁻¹ := by rw [← hy'']; group
      have e1 : μ y' * u = h * (μ y'' * k) * h⁻¹ * scalarGSpin d.QW c₁ := by
        rw [hμy', hu']; group
      have hDconj : ∀ (a b : ↥(GSpin d.QW)) (c : Fˣ),
          weylDisc d.lie ((d.diag (a * b * a⁻¹ * scalarGSpin d.QW c) : ↥d.G) : d.ambientˣ) =
            weylDisc d.lie ((d.diag b : ↥d.G) : d.ambientˣ) := fun a b c => by
        rw [← hcent, weylDisc_diag_scalar_mul, map_mul, map_mul, map_inv, GGPData.weylDisc_conj]
      have hD'' : weylDisc (d.restrictFix x hx).lie (((d.restrictFix x hx).diag y'' :
            ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) =
          weylDisc (d.restrictFix x hx).lie (((d.restrictFix x hx).diag y' :
            ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) := by
        have ex : μ y' * x = h * (μ y'' * x) * h⁻¹ * scalarGSpin d.QW 1 := by
          rw [map_one, mul_one, hμy']
          calc h * μ y'' * h⁻¹ * x = h * μ y'' * (h⁻¹ * x) := by group
            _ = h * (μ y'' * x) * h⁻¹ := by rw [hhi]; group
        have h1 := hF0 y' hy' x hxBU hxT
        have h2 := hF0 y'' hy''ω x hxBU hxT
        rw [ex, hDconj, h2] at h1
        exact mul_right_cancel₀ (weylDisc_pos d (d.diag x)).ne' h1
      rw [e1, hDconj, hF0 y'' hy''ω k hkN hkT, hD'', hu', hDconj]
  · -- `U ⊆ Z(x)`
    intro u hu
    obtain ⟨h, k, c, hh, -, hk, -, rfl⟩ := hUred u hu
    have hhi : h⁻¹ * x = x * h⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hh, mul_assoc, mul_inv_cancel, mul_one]
    calc h * k * h⁻¹ * scalarGSpin d.QW c * x = h * k * h⁻¹ * (scalarGSpin d.QW c * x) := by
          group
      _ = h * k * (h⁻¹ * x) * scalarGSpin d.QW c := by rw [hcent]; group
      _ = h * (k * x) * h⁻¹ * scalarGSpin d.QW c := by rw [hhi]; group
      _ = (h * x) * k * h⁻¹ * scalarGSpin d.QW c := by rw [hk]; group
      _ = x * (h * k * h⁻¹ * scalarGSpin d.QW c) := by rw [hh]; group
  · obtain ⟨h, k, c, hh, hkN, hk, hkT, hu'⟩ := hUred u hu
    exact ⟨h, k, c, hh, hBN hkN.1, hk, hkT, hu'⟩
  · obtain ⟨a, b, hab⟩ := hsmall z hz
    exact ⟨a, b, hab.2⟩

end GGPData

end GSpinGGP
