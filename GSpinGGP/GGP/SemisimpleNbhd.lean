/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.FixDescent
import GSpinGGP.GGP.Steinberg
import GSpinGGP.Foundations.GSpinNearSemisimple
import GSpinGGP.Foundations.IsometryDet
import GSpinGGP.Foundations.CharpolyLimit
import GSpinGGP.GGP.MovedCentralizer
import GSpinGGP.GGP.TorusCount

/-!
# Neighbourhoods of a semisimple element of `GSpin(W)`

Group-theoretic input for the descent of `m_{geom,s}` near a semisimple `x ∈ GSpin(W)(F)` with
`x̄ ≠ 1` (Thesis Prop 12.1.1(i), §6.5; BP Astérisque 418, §11.1–11.2, pp. 233–243).

* `even_finrank_movedSub`: `dim W''_x` is even for semisimple `x`.
* `exists_nhds_conj_eq_pm`: for `y, z ∈ Z(x)` near `x` in `GSpin(W)`, an element conjugating `y`
  to `z` modulo scalars conjugates `x` to `± x`.
* `exists_isOpen_centralizer_diag_le`: an open set `S ∋ x`, stable under conjugation by `Z(x)`
  and under the scalars, with `G_y ⊆ G_x` (in `G = GSpin(W) × GSpin(V)`) for `y ∈ S ∩ Z(x)`;
  `exists_nhds_centralizer_diag_le` is the neighbourhood form.
* `exists_nhds_deltaGGP_eq`: `Δ(u) = Δ(x)` for `u ∈ T_x` near `x` (`F` non-archimedean).
* `torusOf_fixMap_mul_gen`: `T_y = μ(T'_{y'}) · T_u` for `y = μ(y') u` with `G_y ⊆ G_x`.

The centralizer statements are the clause "`G_y ⊆ G_x`" of a `G`-good neighbourhood (Thesis
Prop 12.1.1, after Waldspurger), proved here from the semicontinuity of the rank
(`exists_isOpen_centralizer_le`, `exists_nhds_commute_of_mul_eq_mul`).
-/

noncomputable section

open Filter Topology Module CliffordAlgebra

namespace GSpinGGP

/-! ## 1. `dim W''_x` is even -/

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

/-! ## 2. Conjugacy and centralizers near `x` -/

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

/-- **Conjugacy near `x` in `GSpin(W)`** (`exists_nhds_conj_eq_pm_of_isSS` for `W`): for
`y, z ∈ Z(x)` near `x`, an element of `GSpin(W)` conjugating `y` to `z` modulo scalars conjugates
`x` to `± x`. -/
theorem exists_nhds_conj_eq_pm (x : ↥(GSpin d.QW))
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW)) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, y * x = x * y → z * x = x * z →
      ∀ (g : ↥(GSpin d.QW)) (c : Fˣ), g * y * g⁻¹ = z * scalarGSpin d.QW c →
        g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin d.QW (-1) :=
  exists_nhds_conj_eq_pm_of_isSS d.nondeg x hss

/-- **An explicit domain for `G_y ⊆ G_x`** on `G = GSpin(W) × GSpin(V)` (the clause "`G_y ⊆ G_x`"
of a `G`-good neighbourhood, Thesis Prop 12.1.1): an open set `S ∋ x` of `GSpin(W)(F)`, stable
under conjugation by `Z(x)` and under the scalars, such that `G_y ⊆ G_x` for every `y ∈ S`
commuting with `x`.  `diag x` is semisimple in `C(W) × C(V)` componentwise (`isSS_incl`), and
`S` is the preimage of the product of the sets of `exists_isOpen_centralizer_le` in `C(W)` and
`C(V)`. -/
theorem exists_isOpen_centralizer_diag_le (x : ↥(GSpin d.QW))
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW)) :
    ∃ S : Set ↥(GSpin d.QW), IsOpen S ∧ x ∈ S ∧
      (∀ y ∈ S, ∀ h : ↥(GSpin d.QW), h * x = x * h → h * y * h⁻¹ ∈ S) ∧
      (∀ y ∈ S, ∀ c : Fˣ, y * scalarGSpin d.QW c ∈ S) ∧
      ∀ y ∈ S, y * x = x * y →
        ∀ g : ↥d.G, g * d.diag y = d.diag y * g → g * d.diag x = d.diag x * g := by
  set D : ↥(GSpin d.QW) → d.ambient := fun t => (((d.diag t : ↥d.G) : d.ambientˣ) : d.ambient)
    with hDdef
  have hDmul : ∀ a b, D (a * b) = D a * D b := fun a b => by simp [hDdef, map_mul]
  have hDone : D 1 = 1 := by simp [hDdef]
  have hDcomm : ∀ a b, a * b = b * a → D a * D b = D b * D a := fun a b h => by
    rw [← hDmul, ← hDmul, h]
  have hDsc : ∀ c : Fˣ, D (scalarGSpin d.QW c) = algebraMap F d.ambient (c : F) := fun c => by
    have e : d.diag (scalarGSpin d.QW c) = d.scalarPair c c := by
      change d.pair (_, d.incl _) = _
      rw [incl_scalarGSpin]; rfl
    simp only [hDdef, e]
    rfl
  have hs₁ : IsSS F (D x).1 := hss
  have hs₂ : IsSS F (D x).2 := d.isSS_incl hss
  obtain ⟨S₁, hS₁o, hx₁, hc₁, hm₁, h₁⟩ := exists_isOpen_centralizer_le (𝕜 := F) hs₁
  obtain ⟨S₂, hS₂o, hx₂, hc₂, hm₂, h₂⟩ := exists_isOpen_centralizer_le (𝕜 := F) hs₂
  refine ⟨D ⁻¹' (S₁ ×ˢ S₂), (hS₁o.prod hS₂o).preimage (continuous_coe_diag d), ⟨hx₁, hx₂⟩,
    fun y hy h hh => ?_, fun y hy c => ?_, fun y hy hyx g hg => ?_⟩
  · have hi : D h⁻¹ * D h = 1 := by rw [← hDmul, inv_mul_cancel, hDone]
    have hi' : D h * D h⁻¹ = 1 := by rw [← hDmul, mul_inv_cancel, hDone]
    have hc := hDcomm h x hh
    show D (h * y * h⁻¹) ∈ S₁ ×ˢ S₂
    rw [hDmul, hDmul]
    exact ⟨hc₁ _ hy.1 _ _ (congrArg Prod.fst hi) (congrArg Prod.fst hi')
        (congrArg Prod.fst hc),
      hc₂ _ hy.2 _ _ (congrArg Prod.snd hi) (congrArg Prod.snd hi') (congrArg Prod.snd hc)⟩
  · show D (y * scalarGSpin d.QW c) ∈ S₁ ×ˢ S₂
    rw [hDmul, hDsc, ← Algebra.commutes, ← Algebra.smul_def]
    exact ⟨hm₁ _ hy.1 _ c.ne_zero, hm₂ _ hy.2 _ c.ne_zero⟩
  · set G : d.ambient := ((g : d.ambientˣ) : d.ambient)
    have hcy := hDcomm y x hyx
    have hg' : G * D y = D y * G := by
      have := congrArg (fun w : ↥d.G => ((w : d.ambientˣ) : d.ambient)) hg
      simpa [hDdef, G] using this
    have c₁ := h₁ (D y).1 hy.1 (congrArg Prod.fst hcy) G.1 (congrArg Prod.fst hg')
    have c₂ := h₂ (D y).2 hy.2 (congrArg Prod.snd hcy) G.2 (congrArg Prod.snd hg')
    refine Subtype.ext (Units.ext ?_)
    show G * D x = D x * G
    exact Prod.ext c₁.eq c₂.eq

/-- **`G_y ⊆ G_x` for `y ∈ Z(x)` near `x`**, on `G = GSpin(W) × GSpin(V)`: the neighbourhood
form of `exists_isOpen_centralizer_diag_le`. -/
theorem exists_nhds_centralizer_diag_le (x : ↥(GSpin d.QW))
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW)) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, y * x = x * y →
      ∀ g : ↥d.G, g * d.diag y = d.diag y * g → g * d.diag x = d.diag x * g := by
  obtain ⟨S, hSo, hxS, -, -, hmain⟩ := d.exists_isOpen_centralizer_diag_le x hss
  exact ⟨S, hSo.mem_nhds hxS, hmain⟩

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

/-- **`Δ(t)` computed on `W''_x`**: for `x` semisimple and `t ∈ T_x(F)` with `P(t) − 1` invertible
on `W''_x`, `W''_t = W''_x` and `Δ(t) = |det((P(t) − 1)|_{W''_x})|_F`. -/
theorem deltaGGP_eq_absF_det_of_ne_zero {x t : ↥(GSpin d.QW)}
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (ht : t ∈ d.torusOf x)
    (hmaps : ∀ v ∈ movedSub x,
      ((specP d.QW t : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) - 1) v ∈ movedSub x)
    (h0 : LinearMap.det
      (((specP d.QW t : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) - 1).restrict hmaps) ≠ 0) :
    deltaGGP d t = absF (LinearMap.det
      (((specP d.QW t : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) - 1).restrict hmaps)) := by
  have hinj : Function.Injective
      (((specP d.QW t : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) - 1).restrict hmaps) := by
    rw [← LinearMap.ker_eq_bot, ← not_not (a := _ = ⊥), ← Ne,
      ← LinearMap.det_eq_zero_iff_ker_ne_bot]
    exact h0
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  have heq : movedSub t = movedSub x := by
    refine le_antisymm (d.movedSub_le_of_mem_torusOf hss ht) fun m hm => ?_
    obtain ⟨w, hw⟩ := hsurj ⟨m, hm⟩
    exact ⟨w, congrArg Subtype.val hw⟩
  unfold deltaGGP
  congr 1
  exact det_restrict_congr (by rw [Module.End.one_eq_id]) heq _ _

end GGPData

end Conj

/-! ## 3. `Δ` is constant near `x` on `T_x` -/

section Delta

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]

namespace GGPData

variable (d : GGPData F)

/-- **`Δ(u) = Δ(x)` for `u ∈ T_x` near `x`** (an ingredient for Thesis (12.1.7), via
`Δ = η⁻¹ Δ_x`, Thesis (6.5.13); BP p. 243).  For `u ∈ T_x`, `P(u) − 1` preserves `W''_x`
and kills `W'_x`; its restriction to `W''_x` depends continuously on `u` and is invertible at
`x`, hence near `x`.  There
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
    exact d.deltaGGP_eq_absF_det_of_ne_zero hss hu _ hu0
  refine ⟨_, inter_mem (eventually_absF_eq_of_tendsto (hδc.tendsto x) hx0)
    (hδc.continuousAt.eventually_ne hx0), fun u ⟨h1, h2⟩ hu => ?_⟩
  rw [hΔ u hu h2, hΔ x (d.self_mem_torusOf x) hx0, h1]

end GGPData

end Delta

/-! ## 4. The torus of a point `y = μ(y') u` near `x` -/

section TorusGen

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

namespace GGPData

variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- `μ(GSpin(W'_x)) ∩ T_x` is the scalars: if `μ(h') ∈ T_x`, then `P(h')` fixes `W'_x`, so `h'`
is a scalar (`ker_specP`). -/
theorem exists_eq_scalarGSpin_of_fixMap_mem_torusOf (h' : ↥(GSpin (d.restrictFix x hx).QW))
    (h : GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg h' ∈ d.torusOf x) :
    ∃ c : Fˣ, h' = scalarGSpin _ c :=
  GSpin.exists_eq_scalarGSpin_of_specP_map_eq (d.fixIsoW x) (d.restrictFix x hx).nondeg h'
    fun w => h.2 _ (d.fixIsoW_mem x w)

/-- **The torus of `y = μ(y') u` for general semisimple `x`** (Thesis §6.5, proof of
Lemma 6.5.4 = BP Lemma 11.1.1, pp. 236–237: `G''_y = (G'_x)''_{y'} × (G''_x)_{y''}`): for
`y' ∈ GSpin(W'_x)(F)` and `u ∈ T_x(F)` semisimple with `T_u` commutative (e.g. `u ∈ Γ(G,H)`)
and `W'_u = W'_x`, if every element commuting
with `y = μ(y') u` commutes with `x` (`G_y ⊆ G_x`, `exists_nhds_centralizer_le_of_isSS`), then
`T_y = μ(T'_{y'}) · T_u`.  `T_x` need not be commutative.  Proof of `⊆`: `g ∈ T_y` is
`μ(g') t` with `t ∈ T_x` (`exists_map_mul_of_commute`); then `μ((y'g')⁻¹ g'y') = u t u⁻¹ t⁻¹`
lies in `μ(GSpin(W'_x)) ∩ T_x`, the scalars, so `P(t)` commutes with `P(u)` and `t` commutes with
`u` (`commute_of_commute_specP_of_fixes`, Steinberg's criterion); hence `g' y' = y' g'`.
For `⊇`, `T_u` is commutative and contains `x`, so `T_u ⊆ T_x`. -/
theorem torusOf_fixMap_mul_gen
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (y' : ↥(GSpin (d.restrictFix x hx).QW)) {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    (hfu : fixedSub u = fixedSub x)
    (hus : IsSS F (((u : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (hTuc : ∀ a ∈ d.torusOf u, ∀ b ∈ d.torusOf u, Commute a b)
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
    refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr (hTuc t ht x hxu).symm.eq.symm, ?_⟩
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
      refine commute_of_commute_specP_of_fixes d.nondeg u hus ?_ fun v hv => ?_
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

end GSpinGGP
