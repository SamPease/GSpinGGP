/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.DescentJacobianLocal
import GSpinGGP.TraceFormula.DxTransport
import GSpinGGP.TraceFormula.ThetaF

/-!
# Descent of functions from `G` to `G_x`, and its `χ`-equivariant form

For `x ∈ GSpin(W)(F)` semisimple and a good domain `Ω_x ⊆ G_x(F) = Z_G(diag x)(F)`,
Beuzart-Plessis's lift `f̃` of `φ ∈ S_scusp(Ω_x)` satisfies (Astérisque 418, Prop. 5.7.1(ii),
p. 121): there is `α ∈ C_c^∞(G_x(F)\G(F))` such that for every `g` some `z ∈ G_x(F)` has
`(^{zg} f̃)_{x,Ω_x} = α(g) φ`, where `(^g f)_{x,Ω_x}(y) = η_x^G(y)^{1/2} f(g⁻¹ y g)`.

The distribution `J` is defined on functions with a central character `χ⁻¹` under `A_G(F)`, so one
needs the corresponding property of `f̃_χ = P_χ f̃` (`chiProj`).  Conjugation by
`w ∈ Z̃_G(diag x)`, the centralizer of `diag x` modulo `A_G(F)`, moves `Ω_x` to a subset of
`A_G(F) Ω_x^G` that is disjoint from `Ω_x` when `w ∉ G_x(F)`.  The restriction of `f̃_χ` to
`g⁻¹ Ω_x g` is therefore a sum over `D_x = Z̃_G(diag x)/G_x`, with one translation `z_w` for each
term (`isDescentLift_chiProj`):

  `η_x^G(y)^{1/2} f̃_χ((kg)⁻¹ y (kg)) = ∑_{w ∈ D_x} α(w⁻¹ g) φ_w((k z_w)⁻¹ y (k z_w))`,
  `φ_w(y) = (P_χ φ)(w⁻¹ y w)`, for all `k ∈ G_x(F)`, `y ∈ Ω_x`.

`IsDescentLift` is this property for a finite family of pairs `(α_i, φ_i)`.
-/

noncomputable section

open MeasureTheory Topology Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

/-- **`f` descends to the family `(φ_i)` on `Ω_x ⊆ G_x(F)`, with coefficients `(α_i)`**: each `α_i`
is a continuous function on `G_x(F)\G(F)` with compact support, and for every `g ∈ G(F)` there are
`z_i ∈ G_x(F)` with
`η_x^G(y)^{1/2} f((kg)⁻¹ y (kg)) = ∑_i α_i(g) φ_i((k z_i)⁻¹ y (k z_i))` for `k ∈ G_x(F)`,
`y ∈ Ω_x`.  For one pair and `Ω_x` invariant under `G_x(F)` this is the conclusion of
Beuzart-Plessis, Astérisque 418, Prop. 5.7.1(ii), p. 121: `(^{zg} f)_{x,Ω_x} = α(g) φ` for some
`z ∈ G_x(F)`.  The statement is the same over every local field. -/
structure IsDescentLift {F : Type} [NontriviallyNormedField F] [LocalField F] (d : GGPData F)
    (x : ↥(GSpin d.QW)) (Ωx : Set ↥d.G) (f : ↥d.G → ℂ) {ι : Type*} [Fintype ι]
    (α φ : ι → ↥d.G → ℂ) : Prop where
  continuous : ∀ i, Continuous (α i)
  mul_left : ∀ i, ∀ z ∈ Subgroup.centralizer {d.diag x}, ∀ g, α i (z * g) = α i g
  exists_isCompact : ∀ i, ∃ C : Set ↥d.G, IsCompact C ∧
    Function.support (α i) ⊆ (Subgroup.centralizer {d.diag x} : Set ↥d.G) * C
  exists_translate : ∀ g : ↥d.G, ∃ z : ι → ↥d.G,
    (∀ i, z i ∈ Subgroup.centralizer {d.diag x}) ∧
    ∀ k ∈ Subgroup.centralizer {d.diag x}, ∀ y ∈ Ωx,
      (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (y : d.ambientˣ)) : ℂ) *
        f ((k * g)⁻¹ * y * (k * g)) = ∑ i, α i g * φ i ((k * z i)⁻¹ * y * (k * z i))

section Normalizer

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)}

/-- `Z̃_G(diag x)` normalizes `G_x(F)`. -/
theorem conj_mem_centralizer_of_mem_centralizerModAG {w : ↥d.G}
    (hw : w ∈ d.centralizerModAG (d.diag x)) {z : ↥d.G}
    (hz : z ∈ Subgroup.centralizer {d.diag x}) :
    w * z * w⁻¹ ∈ Subgroup.centralizer {d.diag x} := by
  exact (d.centralizer_subgroupOf_centralizerModAG_normal x).conj_mem
    ⟨z, d.centralizer_le_centralizerModAG _ hz⟩
    (Subgroup.mem_subgroupOf.2 hz) ⟨w, hw⟩

/-- `η_x^G(w y w⁻¹) = η_x^G(y)` for `w ∈ Z̃_G(diag x)`. -/
theorem descentJac_lie_conj_of_mem_centralizerModAG {w : ↥d.G}
    (hw : w ∈ d.centralizerModAG (d.diag x)) (y : ↥d.G) :
    descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) ((w * y * w⁻¹ : ↥d.G) : d.ambientˣ) =
      descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (y : d.ambientˣ) := by
  obtain ⟨ε₁, ε₂, -, -, h⟩ := d.exists_sign_of_mem_centralizerModAG_diag hw
  exact descentJac_conj_of_conj_eq d.lie (fun X hX => d.conj_mem_lie w hX)
    (fun X hX => d.conj_mem_lie w⁻¹ hX) (d.scalarPair_commute ε₁ ε₂)
    (congrArg Subtype.val h) (y : d.ambientˣ)

/-- `η_x^G(a y) = η_x^G(y)` for `a ∈ A_G(F)`, if `W` and `V` are not hyperbolic planes (then
`A_G(F)` consists of the pairs of scalars). -/
theorem descentJac_lie_mul_of_mem_AG (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {a : ↥d.G} (ha : a ∈ d.AG) (y : ↥d.G) :
    descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) ((a * y : ↥d.G) : d.ambientˣ) =
      descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (y : d.ambientˣ) := by
  obtain ⟨c₁, c₂, rfl⟩ := d.exists_eq_scalarPair_of_mem_AG hW hV ha
  exact descentJac_central_mul d.lie (d.scalarPair_commute c₁ c₂) _ _

end Normalizer

section ChiProj

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)}

/-- A function `φ(w⁻¹ · w)` is `χ`-equivariant if `φ` is: `A_G(F)` is central. -/
theorem _root_.GSpinGGP.IsChiEquivariant.comp_conj {χ : CentralCharOn d} {φ : ↥d.G → ℂ}
    (hφ : IsChiEquivariant d χ φ) (w : ↥d.G) :
    IsChiEquivariant d χ fun y => φ (w⁻¹ * y * w) := fun a y => by
  beta_reduce
  rw [← mul_assoc w⁻¹, Subgroup.mem_center_iff.1 (d.AG_le_center a.2) w⁻¹, mul_assoc (a : ↥d.G),
    mul_assoc (a : ↥d.G), hφ]

/-- For `u ∈ G_x(F)` and `φ ∈ C_c(G_x(F))`, the integrand `a ↦ χ(a) φ(a u)` of `P_χ φ(u)` is
integrable on `A_G(F)`. -/
private theorem integrable_chi_mul (χ : CentralCharOn d) {φ : ↥d.G → ℂ}
    (hφ : Continuous fun z : ↥(Subgroup.centralizer {d.diag x}) => φ z)
    (hφc : HasCompactSupport φ) {u : ↥d.G} (hu : u ∈ Subgroup.centralizer {d.diag x}) :
    Integrable (fun a : ↥d.AG => ((χ.toHom a : Circle) : ℂ) * φ ((a : ↥d.G) * u))
      Measure.haar := by
  have hA : ∀ a : ↥d.AG, (a : ↥d.G) * u ∈ Subgroup.centralizer {d.diag x} := fun a =>
    mul_mem (Subgroup.center_le_centralizer _ (d.AG_le_center a.2)) hu
  have hc : Continuous fun a : ↥d.AG => φ ((a : ↥d.G) * u) :=
    hφ.comp ((continuous_subtypeVal.mul continuous_const).subtype_mk hA)
  have hemb : IsClosedEmbedding fun a : ↥d.AG => (a : ↥d.G) * u :=
    (Homeomorph.mulRight u).isClosedEmbedding.comp d.isClosed_AG.isClosedEmbedding_subtypeVal
  exact ((continuous_subtypeVal.comp χ.continuous).mul hc).integrable_of_hasCompactSupport
    (hφc.comp_isClosedEmbedding hemb).mul_left

/-- **The pointwise decomposition over `D_x`**: for `f̃` supported in `Ω_x^G` and `Y ∈ G_x(F)` in
`A_G(F) Ω_x`, at most one `w ∈ D_x` has `w⁻¹ Y w ∈ Ω_x`, and there is one if `Y ∈ Ω_x^G`; hence the
descent property of `f̃` at `w⁻¹ g` gives `η_x^G(Y)^{1/2} f̃((kg)⁻¹ Y (kg))` as a sum over `D_x`. -/
private theorem sqrt_mul_eq_sum_dxReps {Ωx : Set ↥d.G}
    (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx)
    (hrig : ∀ g : ↥d.G, ∀ a ∈ d.AG, ∀ y ∈ Ωx, ∀ z ∈ Ωx, g * y * g⁻¹ = a * z →
      g ∈ d.centralizerModAG (d.diag x))
    {f φ α : ↥d.G → ℂ} (hfs : Function.support f ⊆ d.conjSat Ωx)
    (hφs : Function.support φ ⊆ Ωx) {g : ↥d.G} {z : ↥(d.dxReps x) → ↥d.G}
    (hz : ∀ w, z w ∈ Subgroup.centralizer {d.diag x})
    (hzf : ∀ w : ↥(d.dxReps x), ∀ y ∈ Ωx,
      (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (y : d.ambientˣ)) : ℂ) *
        f ((z w * ((w : ↥d.G)⁻¹ * g))⁻¹ * y * (z w * ((w : ↥d.G)⁻¹ * g))) =
          α ((w : ↥d.G)⁻¹ * g) * φ y)
    {k : ↥d.G} (hk : k ∈ Subgroup.centralizer {d.diag x}) {a y : ↥d.G} (ha : a ∈ d.AG)
    (hy : y ∈ Ωx) :
    (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
        ((a * y : ↥d.G) : d.ambientˣ)) : ℂ) * f ((k * g)⁻¹ * (a * y) * (k * g)) =
      ∑ w : ↥(d.dxReps x), α ((w : ↥d.G)⁻¹ * g) *
        φ ((w : ↥d.G)⁻¹ * ((k * (w * (z w)⁻¹ * (w : ↥d.G)⁻¹))⁻¹ * (a * y) *
          (k * (w * (z w)⁻¹ * (w : ↥d.G)⁻¹))) * w) := by
  have hN : ∀ w : ↥(d.dxReps x), (w : ↥d.G) ∈ d.centralizerModAG (d.diag x) := fun w =>
    d.mem_centralizerModAG_of_mem_dxReps x w.2
  -- the argument of `φ` is `c (w⁻¹ Y w) c⁻¹` with `c ∈ G_x(F)`
  let c : ↥(d.dxReps x) → ↥d.G := fun w => z w * ((w : ↥d.G)⁻¹ * k * w)⁻¹
  have hc : ∀ w, c w ∈ Subgroup.centralizer {d.diag x} := fun w => by
    have h := conj_mem_centralizer_of_mem_centralizerModAG (inv_mem (hN w)) hk
    rw [inv_inv] at h
    exact mul_mem (hz w) (inv_mem h)
  have harg : ∀ w : ↥(d.dxReps x), (w : ↥d.G)⁻¹ * ((k * (w * (z w)⁻¹ * (w : ↥d.G)⁻¹))⁻¹ * (a * y) *
      (k * (w * (z w)⁻¹ * (w : ↥d.G)⁻¹))) * w =
        c w * ((w : ↥d.G)⁻¹ * (a * y) * w) * (c w)⁻¹ := fun w => by simp only [c]; group
  have hconj : ∀ {c u : ↥d.G}, c ∈ Subgroup.centralizer {d.diag x} →
      (c * u * c⁻¹ ∈ Ωx ↔ u ∈ Ωx) := fun {c u} hc => by
    refine ⟨fun h => ?_, hΩ.conj_mem c (Subgroup.mem_centralizer_singleton_iff.1 hc) u⟩
    have := hΩ.conj_mem c⁻¹ (Subgroup.mem_centralizer_singleton_iff.1 (inv_mem hc)) _ h
    rwa [show c⁻¹ * (c * u * c⁻¹) * c⁻¹⁻¹ = u by group] at this
  simp only [harg]
  have hzero : ∀ w : ↥(d.dxReps x), (w : ↥d.G)⁻¹ * (a * y) * w ∉ Ωx →
      φ (c w * ((w : ↥d.G)⁻¹ * (a * y) * w) * (c w)⁻¹) = 0 := fun w hw => by
    by_contra h
    exact hw ((hconj (hc w)).1 (hφs h))
  by_cases hex : ∃ w : ↥(d.dxReps x), (w : ↥d.G)⁻¹ * (a * y) * w ∈ Ωx
  · -- the only nonzero term is the one of this `w`
    obtain ⟨w, hw⟩ := hex
    rw [Finset.sum_eq_single w (fun w' _ hne => ?_) (fun h => absurd (Finset.mem_univ w) h)]
    · rw [← hzf w _ ((hconj (hc w)).2 hw)]
      have hη := descentJac_lie_conj_of_mem_centralizerModAG (x := x)
        (mul_mem (d.centralizer_le_centralizerModAG _ (hc w)) (inv_mem (hN w))) (a * y)
      rw [show c w * ((w : ↥d.G)⁻¹ * (a * y) * w) * (c w)⁻¹ =
        c w * (w : ↥d.G)⁻¹ * (a * y) * (c w * (w : ↥d.G)⁻¹)⁻¹ by group, hη]
      congr 2
      simp only [c]
      group
    · rw [hzero w' fun hw' => hne ?_, mul_zero]
      have h1 : (w' : ↥d.G)⁻¹ * w ∈ Subgroup.centralizer {d.diag x} := by
        refine Subgroup.mem_centralizer_singleton_iff.2 (hΩ.commute_of_conj_mem _ _ hw ?_)
        rwa [show (w' : ↥d.G)⁻¹ * w * ((w : ↥d.G)⁻¹ * (a * y) * w) * ((w' : ↥d.G)⁻¹ * w)⁻¹ =
          (w' : ↥d.G)⁻¹ * (a * y) * w' by group]
      exact Subtype.ext ((d.exists_unique_mem_dxReps x (hN w)).unique ⟨w'.2, h1⟩
        ⟨w.2, by rw [inv_mul_cancel]; exact one_mem _⟩)
  · -- all terms vanish, and so does the left side
    rw [Finset.sum_eq_zero fun w _ => by rw [hzero w fun h => hex ⟨w, h⟩, mul_zero]]
    refine mul_eq_zero_of_right _ (by_contra fun h => hex ?_)
    have h1 := conj_mem_conjSat (hfs h) (k * g)
    rw [show k * g * ((k * g)⁻¹ * (a * y) * (k * g)) * (k * g)⁻¹ = a * y by group] at h1
    obtain ⟨h, y', hy', e⟩ := h1
    obtain ⟨w, ⟨hw, hwh⟩, -⟩ := d.exists_unique_mem_dxReps x (hrig h a ha y' hy' y hy e.symm)
    refine ⟨⟨w, hw⟩, ?_⟩
    rw [e, show w⁻¹ * (h * y' * h⁻¹) * w = w⁻¹ * h * y' * (w⁻¹ * h)⁻¹ by group]
    exact (hconj hwh).2 hy'

/-- **The descent property of `P_χ f̃`** (Beuzart-Plessis, Astérisque 418, Prop. 5.7.1(ii), p. 121,
for functions with a central character).  Let `Ω_x` be a good domain at `diag x`, rigid modulo
`A_G(F)` (`hrig`; a field of `IsDiagProductDomain`), `φ ∈ C_c(G_x(F))` supported in `Ω_x`, and `f̃`
supported in `Ω_x^G` with `(^{zg} f̃)_{x,Ω_x} = α(g) φ` for some `z = z(g) ∈ G_x(F)` (`hlift`).
Then `P_χ f̃` descends to the family `φ_w(y) = (P_χ φ)(w⁻¹ y w)`, `α_w(g) = α(w⁻¹ g)`, indexed by
the representatives `w` of `D_x = Z̃_G(diag x)/G_x`.  The formula is the same for `F = ℝ` and
`F = ℂ`, for Schwartz functions; `F` is ultrametric here because `chiProj` is. -/
theorem isDescentLift_chiProj (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (χ : CentralCharOn d) {Ωx : Set ↥d.G} (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx)
    (hrig : ∀ g : ↥d.G, ∀ a ∈ d.AG, ∀ y ∈ Ωx, ∀ z ∈ Ωx, g * y * g⁻¹ = a * z →
      g ∈ d.centralizerModAG (d.diag x))
    {f φ α : ↥d.G → ℂ} (hfs : Function.support f ⊆ d.conjSat Ωx)
    (hφ : Continuous fun z : ↥(Subgroup.centralizer {d.diag x}) => φ z)
    (hφs : Function.support φ ⊆ Ωx) (hφc : HasCompactSupport φ) (hα : Continuous α)
    (hαz : ∀ z ∈ Subgroup.centralizer {d.diag x}, ∀ g, α (z * g) = α g)
    (hαc : ∃ C : Set ↥d.G, IsCompact C ∧
      Function.support α ⊆ (Subgroup.centralizer {d.diag x} : Set ↥d.G) * C)
    (hlift : ∀ g : ↥d.G, ∃ z ∈ Subgroup.centralizer {d.diag x}, ∀ y ∈ Ωx,
      (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (y : d.ambientˣ)) : ℂ) *
        f ((z * g)⁻¹ * y * (z * g)) = α g * φ y) :
    d.IsDescentLift x Ωx (chiProj d χ f)
      (fun (w : ↥(d.dxReps x)) g => α ((w : ↥d.G)⁻¹ * g))
      (fun w y => chiProj d χ φ ((w : ↥d.G)⁻¹ * y * w)) where
  continuous w := hα.comp (continuous_const.mul continuous_id)
  mul_left w z hz g := by
    have h := conj_mem_centralizer_of_mem_centralizerModAG
      (inv_mem (d.mem_centralizerModAG_of_mem_dxReps x w.2)) hz
    rw [← hαz _ h ((w : ↥d.G)⁻¹ * g)]
    congr 1
    group
  exists_isCompact w := by
    obtain ⟨C, hC, hs⟩ := hαc
    refine ⟨(fun c => (w : ↥d.G) * c) '' C, hC.image (continuous_const.mul continuous_id),
      fun g hg => ?_⟩
    obtain ⟨z, hz, c, hc, e⟩ := hs hg
    refine ⟨w * z * (w : ↥d.G)⁻¹, conj_mem_centralizer_of_mem_centralizerModAG
      (d.mem_centralizerModAG_of_mem_dxReps x w.2) hz, _, ⟨c, hc, rfl⟩, ?_⟩
    simp only at e ⊢
    rw [show (w : ↥d.G) * z * (w : ↥d.G)⁻¹ * (w * c) = w * (z * c) by group, e,
      mul_inv_cancel_left]
  exists_translate g := by
    choose z hz hzf using fun w : ↥(d.dxReps x) => hlift ((w : ↥d.G)⁻¹ * g)
    have hN : ∀ w : ↥(d.dxReps x), (w : ↥d.G) ∈ d.centralizerModAG (d.diag x) := fun w =>
      d.mem_centralizerModAG_of_mem_dxReps x w.2
    have hz' : ∀ w : ↥(d.dxReps x), (w : ↥d.G) * (z w)⁻¹ * (w : ↥d.G)⁻¹ ∈
        Subgroup.centralizer {d.diag x} := fun w =>
      conj_mem_centralizer_of_mem_centralizerModAG (hN w) (inv_mem (hz w))
    refine ⟨_, hz', fun k hk y hy => ?_⟩
    have hcen : ∀ (a : ↥d.AG) (u : ↥d.G), u * a = a * u := fun a u =>
      Subgroup.mem_center_iff.1 (d.AG_le_center a.2) u
    have hmove : ∀ (a : ↥d.AG) (s u t : ↥d.G), (a : ↥d.G) * (s * u * t) = s * (a * u) * t :=
      fun a s u t => by rw [← mul_assoc s, hcen a s]; simp only [mul_assoc]
    have hy' : y ∈ Subgroup.centralizer {d.diag x} :=
      Subgroup.mem_centralizer_singleton_iff.2 (hΩ.commute y hy)
    -- both sides are integrals over `A_G(F)`; compare the integrands
    simp only [GSpinGGP.chiProj]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun w _ => ?_]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      have h := sqrt_mul_eq_sum_dxReps hΩ hrig (g := g) hfs hφs hz hzf hk a.2 hy
      rw [descentJac_lie_mul_of_mem_AG hW hV a.2] at h
      beta_reduce
      rw [hmove, mul_left_comm, h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hmove, hmove, mul_left_comm]
    · refine (integrable_chi_mul χ hφ hφc ?_).const_mul _
      have h := conj_mem_centralizer_of_mem_centralizerModAG (inv_mem (hN w))
        (mul_mem (mul_mem (inv_mem (mul_mem hk (hz' w))) hy') (mul_mem hk (hz' w)))
      rwa [inv_inv] at h

end ChiProj

end GGPData

end GSpinGGP
