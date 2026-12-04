/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.MGeomInduction
import GSpinGGP.GGP.TorusEmbed
import GSpinGGP.Foundations.RangeAddDet

/-!
# Descent of `m_{geom,s}` to the centralizer of a non-central semisimple element

Step (S1) of `tendsto_mGeomS_of_mem_QC_of_steps` (Thesis Prop 12.1.1(i), proof of (12.1.6)–(12.1.7)
= BP Astérisque 418, Prop 11.2.1, (11.2.10)–(11.2.11), pp. 242–243): near a semisimple
`x ∈ GSpin(W)(F)` with `x̄ ≠ 1`, `m_{geom,s}` of the datum `d` is expressed through `m_{geom,s}` of
the descended datum `d' = restrictFix x` of `(W'_x, V'_x)` (Thesis §6.5 (6.5.1)).

* §1 **Central characters** (`CentralCharOn.restrictFix`).  If neither `W'_x` nor `V'_x` is a
  hyperbolic plane, `A_{G'_x}(F)` is the group of pairs of scalars, which `fixEmbed` maps onto the
  pairs of scalars of `G`; so `χ ∘ fixEmbed` is a central character of `d'`, and functions
  `g' ↦ θ(fixEmbed g' · v)` transform under it (`mul_fixEmbed_of_mem_QC`).  If `W'_x` or `V'_x` is a
  hyperbolic plane, `A_{G'_x}(F)` contains the whole factor `GSpin(W'_x)` (or `GSpin(V'_x)`), which
  does not map into `A_G(F)`; no central character is induced.  The limit then exists for every
  function on the descended datum (`tendsto_mGeomS_of_isHypPlane_W`, `_V`), so no central
  character is needed there.
* §2 **`Δ` on the centralizer** (Thesis (6.5.9), (6.5.12), (6.5.13)): for `y' ∈ GSpin(W'_x)(F)` and
  `u ∈ T_x(F)` semisimple, `Δ(y' u) = Δ'(y') Δ(u)` (`deltaGGP_fixMap_mul`).  Thus `Δ = Δ' · η` with
  `η(y' u) = Δ(u)` depending on the torus coordinate only.
* §3 **The descent decomposition** (`DescentDecomposition`): the form of Thesis (12.1.7)
  (BP (11.2.11)) used by (S1), after BP's tensor decomposition of quasi-characters on
  `G_x = G'_x · G''_x` (BP Prop 4.4.1(v), p. 92) is replaced by a finite decomposition:
  `m_{geom,s}(θ) = Σ_i f_i(s) m'_{geom,s}(θ'_i)` for `θ` supported near `x`, finitely many
  `θ'_i ∈ QC(G'_x(F), χ')`, and scalar functions `f_i` with a limit at `0⁺` (for `p`-adic `F`
  the factor `η^{1/2−s}` is locally constant near `x`).
* §4 **(S1) from the descent decomposition** (`exists_good_nhd_of_descentDecomposition`,
  `step_S1_of_descentDecomposition`): with the induction hypothesis for `d'`, the decomposition
  gives the good neighbourhood of (S1).
-/

noncomputable section

open MeasureTheory Topology Filter

namespace GSpinGGP

section LocalFieldPart

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

/-! ## 1. Central characters of the descended datum -/

namespace GGPData

variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- `fixEmbed` maps a pair of scalars `(c₁, c₂)` of `G'_x` to the pair of scalars `(c₁, c₂)` of
`G`. -/
theorem fixEmbed_scalarPair (c₁ c₂ : Fˣ) :
    d.fixEmbed hx ((d.restrictFix x hx).scalarPair c₁ c₂) = d.scalarPair c₁ c₂ := by
  apply d.G_ext
  · rw [fst_fixEmbed]
    change GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg
      (scalarGSpin (d.restrictFix x hx).QW c₁) = scalarGSpin d.QW c₁
    exact map_scalarGSpin _ _ c₁
  · rw [snd_fixEmbed]
    change GSpin.map (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV
      (scalarGSpin (d.restrictFix x hx).QV c₂) = scalarGSpin d.QV c₂
    exact map_scalarGSpin _ _ c₂

/-- `fixEmbed` maps `A_{G'_x,H'_x}(F)` onto `A_{G,H}(F)`: `(c, c) ↦ (c, c)`. -/
theorem fixEmbed_diag_scalarGSpin (c : Fˣ) :
    d.fixEmbed hx ((d.restrictFix x hx).diag (scalarGSpin (d.restrictFix x hx).QW c)) =
      d.diag (scalarGSpin d.QW c) := by
  have e₁ : (d.restrictFix x hx).diag (scalarGSpin (d.restrictFix x hx).QW c) =
      (d.restrictFix x hx).scalarPair c c := by
    change (d.restrictFix x hx).pair (_, (d.restrictFix x hx).incl _) = _
    rw [incl_scalarGSpin]; rfl
  have e₂ : d.diag (scalarGSpin d.QW c) = d.scalarPair c c := by
    change d.pair (_, d.incl _) = _
    rw [incl_scalarGSpin]; rfl
  rw [e₁, e₂, fixEmbed_scalarPair]

/-- `fixEmbed : G'_x(F) → G(F)` is continuous. -/
theorem continuous_fixEmbed : Continuous (d.fixEmbed hx) :=
  d.continuous_pair.comp
    (((GSpin.continuous_map (d.fixIsoW x) (d.restrictFix x hx).nondeg).comp
      (d.restrictFix x hx).continuous_fst).prodMk
      ((GSpin.continuous_map (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV).comp
        (d.restrictFix x hx).continuous_snd))

/-- Without hyperbolic-plane factors in `(W'_x, V'_x)`, `fixEmbed` maps `A_{G'_x}(F)` into
`A_G(F)` (both are groups of pairs of scalars). -/
theorem fixEmbed_mem_AG (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW)
    (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV) {a : ↥(d.restrictFix x hx).G}
    (ha : a ∈ (d.restrictFix x hx).AG) : d.fixEmbed hx a ∈ d.AG := by
  obtain ⟨c₁, c₂, rfl⟩ := (d.restrictFix x hx).exists_eq_scalarPair_of_mem_AG hW' hV' ha
  rw [fixEmbed_scalarPair]
  exact d.scalarPair_mem_AG c₁ c₂

/-- `A_{G'_x}(F) → A_G(F)`, the restriction of `fixEmbed` (no hyperbolic planes in
`(W'_x, V'_x)`). -/
def fixEmbedAG (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW)
    (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV) : ↥(d.restrictFix x hx).AG →* ↥d.AG :=
  ((d.fixEmbed hx).comp (d.restrictFix x hx).AG.subtype).codRestrict d.AG
    fun a => d.fixEmbed_mem_AG hx hW' hV' a.2

@[simp] theorem coe_fixEmbedAG (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW)
    (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV) (a : ↥(d.restrictFix x hx).AG) :
    ((d.fixEmbedAG hx hW' hV' a : ↥d.AG) : ↥d.G) = d.fixEmbed hx a := rfl

end GGPData

namespace CentralCharOn

variable {d : GGPData F} {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- **The central character of the descended datum** (Thesis (12.1.6)–(12.1.7), written there
`χ|_{A_{G_x}(F)}`): for `(W'_x, V'_x)` without a
hyperbolic plane, `χ' = χ ∘ fixEmbed` on `A_{G'_x}(F) = {(c₁, c₂)}`, i.e.
`χ'(c₁, c₂) = χ(c₁, c₂)`.  It is trivial on `A_{G'_x,H'_x}(F)` because `fixEmbed` maps it onto
`A_{G,H}(F)`. -/
def restrictFix (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW)
    (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV) (χ : CentralCharOn d) :
    CentralCharOn (d.restrictFix x hx) where
  toHom := χ.toHom.comp (d.fixEmbedAG hx hW' hV')
  continuous := χ.continuous.comp
    (((d.continuous_fixEmbed hx).comp continuous_subtypeVal).subtype_mk _)
  trivial_AGH a ha := by
    obtain ⟨c, rfl⟩ := ha
    have h := χ.trivial_AGH (d.diag (scalarGSpin d.QW c)) ⟨c, rfl⟩
    refine (congrArg χ.toHom (Subtype.ext ?_)).trans h
    exact d.fixEmbed_diag_scalarGSpin hx c

theorem restrictFix_apply (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW)
    (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV) (χ : CentralCharOn d)
    (a : ↥(d.restrictFix x hx).AG) :
    (χ.restrictFix hx hW' hV').toHom a = χ.toHom (d.fixEmbedAG hx hW' hV' a) := rfl

end CentralCharOn

/-! ## 2. `Δ` on the centralizer -/

section Delta

variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {Q : QuadraticForm F V}

omit [FiniteDimensional F V] in
/-- `P(a) − 1` kills `W''_b` when `W''_b ⊆ W'_a`. -/
theorem specP_sub_one_mul_eq_zero {a b : GSpin Q} (h : movedSub b ≤ fixedSub a) :
    ((specP Q a : V →ₗ[F] V) - LinearMap.id) * ((specP Q b : V →ₗ[F] V) - LinearMap.id) = 0 := by
  refine LinearMap.ext fun v => ?_
  have hv := h (LinearMap.mem_range_self _ v)
  exact hv

omit [FiniteDimensional F V] in
/-- `P(ab) − 1 = (P(a) − 1) + (P(b) − 1)` when `W''_b ⊆ W'_a`. -/
theorem specP_mul_sub_one {a b : GSpin Q} (h : movedSub b ≤ fixedSub a) :
    (specP Q (a * b) : V →ₗ[F] V) - LinearMap.id =
      ((specP Q a : V →ₗ[F] V) - LinearMap.id) + ((specP Q b : V →ₗ[F] V) - LinearMap.id) := by
  refine LinearMap.ext fun v => ?_
  have hv : specP Q a (specP Q b v - v) - (specP Q b v - v) = 0 := h (LinearMap.mem_range_self _ v)
  rw [map_sub] at hv
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply, LinearEquiv.coe_coe,
    specP_mul_apply]
  linear_combination (norm := module) hv

/-- **`W''_{ab} = W''_a ⊕ W''_b` and `det((P(ab) − 1)|_{W''_{ab}}) = det(…a…) det(…b…)`** when
`a` and `b` move complementary pieces (`W''_a ⊆ W'_b`, `W''_b ⊆ W'_a`) and `W'_a ∩ W''_a = 0`,
`W'_b ∩ W''_b = 0` (e.g. `a`, `b` semisimple). -/
theorem det_movedSub_mul {a b : GSpin Q} (hab : movedSub b ≤ fixedSub a)
    (hba : movedSub a ≤ fixedSub b) (ha : fixedSub a ⊓ movedSub a = ⊥)
    (hb : fixedSub b ⊓ movedSub b = ⊥) :
    LinearMap.det (((specP Q (a * b) : V →ₗ[F] V) - LinearMap.id).restrict
        (p := movedSub (a * b)) (q := movedSub (a * b)) (fun v _ => LinearMap.mem_range_self _ v)) =
      LinearMap.det (((specP Q a : V →ₗ[F] V) - LinearMap.id).restrict
        (p := movedSub a) (q := movedSub a) (fun v _ => LinearMap.mem_range_self _ v)) *
      LinearMap.det (((specP Q b : V →ₗ[F] V) - LinearMap.id).restrict
        (p := movedSub b) (q := movedSub b) (fun v _ => LinearMap.mem_range_self _ v)) := by
  have e := specP_mul_sub_one hab
  have key := det_restrict_range_add_of_mul_eq_zero (specP_sub_one_mul_eq_zero hab)
    (specP_sub_one_mul_eq_zero hba) ha hb
  refine (det_restrict_congr e (by unfold movedSub; rw [e]) _ _).trans key

end Delta

namespace GGPData

variable (d : GGPData F)

/-- **`Δ(ab) = Δ(a) Δ(b)`** for `a, b ∈ GSpin(W)(F)` moving complementary pieces
(`W''_a ⊆ W'_b`, `W''_b ⊆ W'_a`), with `W'_a ∩ W''_a = W'_b ∩ W''_b = 0`. -/
theorem deltaGGP_mul_of_moved_le_fixed {a b : ↥(GSpin d.QW)} (hab : movedSub b ≤ fixedSub a)
    (hba : movedSub a ≤ fixedSub b) (ha : fixedSub a ⊓ movedSub a = ⊥)
    (hb : fixedSub b ⊓ movedSub b = ⊥) :
    deltaGGP d (a * b) = deltaGGP d a * deltaGGP d b := by
  unfold deltaGGP
  rw [det_movedSub_mul hab hba ha hb, absF_mul]

variable {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- The image of `GSpin(W'_x) → GSpin(W)` moves only vectors of `W'_x`. -/
theorem movedSub_fixMap_le (y' : ↥(GSpin (d.restrictFix x hx).QW)) :
    movedSub (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y') ≤ fixedSub x := by
  rw [movedSub_map]
  rintro _ ⟨w, -, rfl⟩
  exact d.fixIsoW_mem x w

/-- An element of `T_x` moves only vectors orthogonal to `W'_x`. -/
theorem polar_fixIsoW_movedSub {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    {v : Fin d.m → F} (hv : v ∈ movedSub u) (w : Fin (d.fixDim x) → F) :
    QuadraticMap.polar d.QW (d.fixIsoW x w) v = 0 := by
  obtain ⟨z, rfl⟩ := hv
  have hw : specP d.QW u (d.fixIsoW x w) = d.fixIsoW x w := hu.2 _ (d.fixIsoW_mem x w)
  have h := bform_specP u (d.fixIsoW x w) z
  rw [hw] at h
  rw [polar_eq_two_mul_bform]
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe, map_sub, h, sub_self,
    mul_zero]

/-- **`Δ(y' u) = Δ'(y') Δ(u)`** (Thesis (6.5.9), (6.5.12), (6.5.13): `Δ = Δ^{G'_x} · η` on the centralizer
`G'_x · T_x` of `x`, with `η(y' u) = Δ(u)`): for `y' ∈ GSpin(W'_x)(F)` and `u ∈ T_x(F)`, with
`W'_{y'} ∩ W''_{y'} = 0` and `W'_u ∩ W''_u = 0` (e.g. `y'` and `u` semisimple). -/
theorem deltaGGP_fixMap_mul (y' : ↥(GSpin (d.restrictFix x hx).QW)) {u : ↥(GSpin d.QW)}
    (hu : u ∈ d.torusOf x) (hy' : fixedSub y' ⊓ movedSub y' = ⊥)
    (hu' : fixedSub u ⊓ movedSub u = ⊥) :
    deltaGGP d (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) =
      deltaGGP (d.restrictFix x hx) y' * deltaGGP d u := by
  have hmv := d.movedSub_fixMap_le hx y'
  have hdel := deltaGGP_map (d := d) (d.fixIsoW x) y'
  generalize hadef : GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' = a at hmv hdel ⊢
  have hab : movedSub u ≤ fixedSub a := fun v hv => by
    show (specP d.QW a : (Fin d.m → F) →ₗ[F] _) v - v = 0
    rw [← hadef, LinearEquiv.coe_coe,
      specP_map_apply_of_orth _ _ _ (d.polar_fixIsoW_movedSub hu hv), sub_self]
  have hba : movedSub a ≤ fixedSub u := fun v hv => by
    show (specP d.QW u : (Fin d.m → F) →ₗ[F] _) v - v = 0
    rw [LinearEquiv.coe_coe, hu.2 v (hmv hv), sub_self]
  have ha : fixedSub a ⊓ movedSub a = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hv1, hv2⟩
    rw [← hadef, movedSub_map] at hv2
    obtain ⟨w, hw, rfl⟩ := hv2
    have hfix : w ∈ fixedSub y' := by
      have h1 : specP d.QW a (d.fixIsoW x w) = d.fixIsoW x w := by
        have := LinearMap.mem_ker.mp hv1
        simpa [sub_eq_zero] using this
      rw [← hadef, specP_map_apply] at h1
      show (specP _ y' : _ →ₗ[F] _) w - w = 0
      rw [LinearEquiv.coe_coe, d.fixIsoW_injective x h1, sub_self]
    have : w ∈ fixedSub y' ⊓ movedSub y' := ⟨hfix, hw⟩
    rw [hy'] at this
    rw [(Submodule.mem_bot F).mp this, map_zero]
    exact zero_mem _
  rw [deltaGGP_mul_of_moved_le_fixed d hab hba ha hu', hdel]

/-! ### The torus `T_y` of a point `y = y' u` of the centralizer of `x` -/

/-- Elements of `T_x` commute with the image of `GSpin(W'_x)` (they fix `W'_x` pointwise). -/
theorem commute_fixMap_of_mem_torusOf {t : ↥(GSpin d.QW)} (ht : t ∈ d.torusOf x)
    (g' : ↥(GSpin (d.restrictFix x hx).QW)) :
    Commute t (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg g') :=
  GSpin.commute_map_of_specP_eq _ _ (fun w => ht.2 _ (d.fixIsoW_mem x w)) g'

/-- `μ(W'_{y'}) ⊆ W'_{y' u}` for `u ∈ T_x`. -/
theorem fixIsoW_mem_fixedSub_fixMap_mul (y' : ↥(GSpin (d.restrictFix x hx).QW))
    {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x) {w : Fin (d.fixDim x) → F}
    (hw : w ∈ fixedSub y') :
    d.fixIsoW x w ∈ fixedSub (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) := by
  have hw' : specP _ y' w = w := by simpa [fixedSub, sub_eq_zero] using hw
  show (specP d.QW (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) :
    (Fin d.m → F) →ₗ[F] (Fin d.m → F)) (d.fixIsoW x w) - d.fixIsoW x w = 0
  rw [LinearEquiv.coe_coe, specP_mul_apply, hu.2 _ (d.fixIsoW_mem x w), specP_map_apply, hw',
    sub_self]

include hx in
/-- A vector of `W'_x` orthogonal to `W'_x` is zero (`W'_x` is nondegenerate). -/
theorem eq_zero_of_polar_fixIsoW_eq_zero {z : Fin (d.fixDim x) → F}
    (h : ∀ w', QuadraticMap.polar d.QW (d.fixIsoW x w') (d.fixIsoW x z) = 0) : z = 0 := by
  refine (isNondeg_iff _).mp (d.restrictFix x hx).nondeg z fun w' => ?_
  have h2 := h w'
  rw [polar_eq_two_mul_bform, bform_isometry] at h2
  rw [bform_comm]
  exact (mul_eq_zero.mp h2).resolve_left (Invertible.ne_zero 2)

/-- `P(u)`, `u ∈ T_x`, preserves `(W'_x)^⊥`. -/
theorem polar_fixIsoW_specP_of_mem_torusOf {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    {v : Fin d.m → F} (hv : ∀ w', QuadraticMap.polar d.QW (d.fixIsoW x w') v = 0)
    (w' : Fin (d.fixDim x) → F) :
    QuadraticMap.polar d.QW (d.fixIsoW x w') (specP d.QW u v) = 0 := by
  have h1 : specP d.QW u (d.fixIsoW x w') = d.fixIsoW x w' := hu.2 _ (d.fixIsoW_mem x w')
  have h2 := bform_specP u (d.fixIsoW x w') v
  rw [h1] at h2
  rw [polar_eq_two_mul_bform, h2, ← polar_eq_two_mul_bform]
  exact hv w'

/-- **`W'_{y' u} = μ(W'_{y'})`** for `u ∈ T_x` with `W'_u = W'_x`: a vector fixed by `y' u` has no
component in `W''_x = (W'_x)^⊥`. -/
theorem exists_eq_fixIsoW_of_mem_fixedSub_fixMap_mul (y' : ↥(GSpin (d.restrictFix x hx).QW))
    {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x)
    {v : Fin d.m → F}
    (hv : v ∈ fixedSub (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u)) :
    ∃ w ∈ fixedSub y', d.fixIsoW x w = v := by
  obtain ⟨w, v'', rfl, horth⟩ := exists_orthogonal_decomp (d.fixIsoW x)
    (d.restrictFix x hx).nondeg v
  have hv' : specP d.QW (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u)
      (d.fixIsoW x w + v'') = d.fixIsoW x w + v'' := by simpa [fixedSub, sub_eq_zero] using hv
  have huorth := d.polar_fixIsoW_specP_of_mem_torusOf hu horth
  rw [specP_mul_apply, map_add, hu.2 _ (d.fixIsoW_mem x w), map_add, specP_map_apply,
    specP_map_apply_of_orth _ _ _ huorth] at hv'
  -- `μ(P(y') w − w) = v'' − P(u) v''` lies in `W'_x ∩ (W'_x)^⊥ = 0`
  have hz : specP _ y' w - w = 0 := by
    refine d.eq_zero_of_polar_fixIsoW_eq_zero hx fun w' => ?_
    have he : d.fixIsoW x (specP _ y' w - w) = v'' - specP d.QW u v'' := by
      rw [map_sub]; linear_combination (norm := module) hv'
    rw [he, QuadraticMap.polar_sub_right, horth, huorth, sub_self]
  have hw : specP _ y' w = w := sub_eq_zero.mp hz
  have hu'' : specP d.QW u v'' = v'' := by
    rw [hw] at hv'; linear_combination (norm := module) hv'
  have hv''x : v'' ∈ fixedSub x := by
    rw [← hfu]; show (specP d.QW u : (Fin d.m → F) →ₗ[F] _) v'' - v'' = 0
    rw [LinearEquiv.coe_coe, hu'', sub_self]
  obtain ⟨z, rfl⟩ := d.fixIsoW_surj x hv''x
  have : z = 0 := d.eq_zero_of_polar_fixIsoW_eq_zero hx horth
  subst this
  refine ⟨w, ?_, by rw [map_zero, add_zero]⟩
  show (specP _ y' : _ →ₗ[F] _) w - w = 0
  rw [LinearEquiv.coe_coe, hz]

/-- **The torus of `y = y' u`** (Thesis §6.5, proof of Lemma 6.5.4 = BP Lemma 11.1.1, p. 236:
`G''_y = (G'_x)''_{y'} × (G''_x)_{y''}`): for `x` with `T_x` commutative, `y' ∈ GSpin(W'_x)(F)`
and `u ∈ T_x(F)` with `W'_u = W'_x`, if every element commuting with `y = μ(y') u` commutes with
`x` (`G_y ⊆ G_x`, true for `y` in a `G`-good neighbourhood of `x`), then
`T_y = μ(T'_{y'}) · T_x`. -/
theorem torusOf_fixMap_mul
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (hTx : ∀ a ∈ d.torusOf x, ∀ b ∈ d.torusOf x, Commute a b)
    (y' : ↥(GSpin (d.restrictFix x hx).QW)) {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    (hfu : fixedSub u = fixedSub x)
    (hcent : ∀ g : ↥(GSpin d.QW),
      g * (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) =
        (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) * g → g * x = x * g) :
    d.torusOf (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) =
      ((d.restrictFix x hx).torusOf y').map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg)
        ⊔ d.torusOf x := by
  set μ := GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg
  have hinj : Function.Injective μ := GSpin.map_injective _ _
  apply le_antisymm
  · rintro g ⟨hg1, hg2⟩
    have hgy := Subgroup.mem_centralizer_singleton_iff.mp hg1
    obtain ⟨g', t, ht, rfl⟩ := exists_map_mul_of_commute d.nondeg (d.fixIsoW x)
      (d.restrictFix x hx).nondeg hss d.fixIsoW_range (hcent _ hgy)
    have htc : ∀ h', Commute t (μ h') := d.commute_fixMap_of_mem_torusOf hx ht
    have hcomm : g' * y' = y' * g' := by
      apply hinj
      have e : μ g' * t * (μ y' * u) = μ y' * u * (μ g' * t) := hgy
      have htu : t * u = u * t := hTx _ ht _ hu
      have e1 : μ g' * t * (μ y' * u) = μ g' * μ y' * (t * u) := by
        rw [mul_assoc, ← mul_assoc t, (htc y').eq]; simp only [mul_assoc]
      have e2 : μ y' * u * (μ g' * t) = μ y' * μ g' * (u * t) := by
        rw [mul_assoc, ← mul_assoc u, (d.commute_fixMap_of_mem_torusOf hx hu g').eq]
        simp only [mul_assoc]
        rfl
      rw [e1, e2, ← htu] at e
      rw [map_mul, map_mul]
      exact mul_right_cancel e
    have hfix : g' ∈ fixerOf _ (fixedSub y') := fun w hw => by
      have h := hg2 _ (d.fixIsoW_mem_fixedSub_fixMap_mul hx y' hu hw)
      rw [specP_mul_apply, ht.2 _ (d.fixIsoW_mem x w), specP_map_apply] at h
      exact d.fixIsoW_injective x h
    exact Subgroup.mul_mem _
      (Subgroup.mem_sup_left ⟨g', ⟨Subgroup.mem_centralizer_singleton_iff.mpr hcomm, hfix⟩, rfl⟩)
      (Subgroup.mem_sup_right ht)
  · refine sup_le ?_ ?_
    · rintro _ ⟨g', ⟨hg1, hg2⟩, rfl⟩
      have hg' := Subgroup.mem_centralizer_singleton_iff.mp hg1
      refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr ?_, fun v hv => ?_⟩
      · exact (hg'.map μ).mul_right (d.commute_fixMap_of_mem_torusOf hx hu g').symm
      · obtain ⟨w, hw, rfl⟩ := d.exists_eq_fixIsoW_of_mem_fixedSub_fixMap_mul hx y' hu hfu hv
        rw [specP_map_apply, hg2 w hw]
    · intro t ht
      refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr ?_, fun v hv => ?_⟩
      · exact (d.commute_fixMap_of_mem_torusOf hx ht y').mul_right (hTx _ ht _ hu)
      · obtain ⟨w, -, rfl⟩ := d.exists_eq_fixIsoW_of_mem_fixedSub_fixMap_mul hx y' hu hfu hv
        exact ht.2 _ (d.fixIsoW_mem x w)

end GGPData

end LocalFieldPart

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **Descended functions transform by `χ'`**: if `θ ∈ QC d χ`, `v ∈ G(F)` and
`θ' (g') = θ (fixEmbed g' · v)`, then `θ'(a g') = χ'(a)⁻¹ θ'(g')` for `a ∈ A_{G'_x}(F)` whenever
`fixEmbed g' · v` is regular. -/
theorem mul_fixEmbed_of_mem_QC (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ) (v : ↥d.G)
    (a : ↥(d.restrictFix x hx).AG) (g' : ↥(d.restrictFix x hx).G)
    (hreg : d.fixEmbed hx g' * v ∈ regularSet d.G d.lie) :
    θ (d.fixEmbed hx ((a : ↥(d.restrictFix x hx).G) * g') * v) =
      ((((χ.restrictFix hx hW' hV').toHom a)⁻¹ : Circle) : ℂ) * θ (d.fixEmbed hx g' * v) := by
  rw [map_mul, mul_assoc, CentralCharOn.restrictFix_apply]
  exact hθ.2 (d.fixEmbedAG hx hW' hV' a) _ hreg

/-! ## 3. The descent decomposition -/

variable (ψ : NontrivialAddChar F)

/-- **The descent decomposition at `x`** (Thesis (12.1.6)–(12.1.7) = BP (11.2.10)–(11.2.11),
pp. 242–243, in the form used for (S1)): there is an invariant clopen neighbourhood `Ω` of `x`
such that for every `θ ∈ QC d χ` vanishing on the regular elements outside `Ω`,
`m_{geom,s}(θ) = Σ_i f_i(s) m'_{geom,s}(θ'_i)` for all `s > 0`, for finitely many functions `θ'_i`
on the descended datum `d' = restrictFix x` and scalar functions `f_i` with a limit at `0⁺`; when
`(W'_x, V'_x)` has no hyperbolic plane, `θ'_i ∈ QC(G'_x(F), χ')` with
`χ' = CentralCharOn.restrictFix χ`.  BP writes `θ` near `x` as an element of
`QC(G'_x) ⊗̂ QC(G''_x)` (BP Prop 4.4.1(v), p. 92, printed for `F = ℝ`) and uses the continuity of
`m_{x,geom,s}`; here the decomposition is finite (`p`-adic `F`: `θ` near `x` is locally constant
in the torus coordinate). -/
def DescentDecomposition (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)) (χ : CentralCharOn d) : Prop :=
  ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ d.diag x ∈ Ω ∧
    ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0) →
      ∃ (n : ℕ) (θ' : Fin n → ↥(d.restrictFix x hx).G → ℂ) (f : Fin n → ℝ → ℂ),
        (∀ (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW)
          (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV) (i : Fin n),
          θ' i ∈ QC (d.restrictFix x hx) (χ.restrictFix hx hW' hV')) ∧
        (∀ i, ∃ L : ℂ, Tendsto (f i) (𝓝[>] (0 : ℝ)) (𝓝 L)) ∧
        ∀ s : ℝ, 0 < s →
          mGeomS ψ d θ s = ∑ i, f i s * mGeomS ψ (d.restrictFix x hx) (θ' i) s

/-! ## 4. (S1) from the descent decomposition -/

/-- **Thesis (12.1.6)–(12.1.7) ⇒ the good neighbourhood of (S1)**: given the limit for every
quasi-character of the descended datum (the induction hypothesis), the descent decomposition at
`x` gives an invariant clopen neighbourhood of `x` on which the limit exists.  When `W'_x` or `V'_x`
is a hyperbolic plane the limit for `d'` holds for every function. -/
theorem exists_good_nhd_of_descentDecomposition (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hIH : ∀ (χ' : CentralCharOn (d.restrictFix x hx)) (θ' : ↥(d.restrictFix x hx).G → ℂ),
      θ' ∈ QC (d.restrictFix x hx) χ' →
      ∃ L : ℂ, Tendsto (mGeomS ψ (d.restrictFix x hx) θ') (𝓝[>] (0 : ℝ)) (𝓝 L))
    {χ : CentralCharOn d} (hD : DescentDecomposition ψ d hx χ) :
    ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ d.diag x ∈ Ω ∧
      ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0) →
        ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  obtain ⟨Ω, hΩ, hxΩ, hdec⟩ := hD
  refine ⟨Ω, hΩ, hxΩ, fun θ hθ hvan => ?_⟩
  obtain ⟨n, θ', f, hθ', hf, heq⟩ := hdec θ hθ hvan
  have hlim : ∀ i, ∃ L : ℂ,
      Tendsto (mGeomS ψ (d.restrictFix x hx) (θ' i)) (𝓝[>] (0 : ℝ)) (𝓝 L) := fun i => by
    by_cases hW' : IsHypPlane (d.restrictFix x hx).QW
    · exact tendsto_mGeomS_of_isHypPlane_W ψ _ hW' _
    by_cases hV' : IsHypPlane (d.restrictFix x hx).QV
    · exact tendsto_mGeomS_of_isHypPlane_V ψ _ hV' _
    exact hIH _ _ (hθ' hW' hV' i)
  choose Lf hLf using hf
  choose Lm hLm using hlim
  refine ⟨∑ i, Lf i * Lm i, ?_⟩
  have hsum : Tendsto (fun s => ∑ i, f i s * mGeomS ψ (d.restrictFix x hx) (θ' i) s)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ i, Lf i * Lm i)) :=
    tendsto_finsetSum _ fun i _ => (hLf i).mul (hLm i)
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (heq s hs).symm

/-- **Step (S1) of `tendsto_mGeomS_of_mem_QC_of_steps` from the descent decomposition**: if the
descent decomposition holds at every semisimple `x` with `x̄ ≠ 1` (for every datum without a
hyperbolic-plane factor and every `χ`), then (S1) holds, in exactly the form required by
`tendsto_mGeomS_of_mem_QC_of_steps`. -/
theorem step_S1_of_descentDecomposition
    (hD : ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ (x : ↥(GSpin d.QW)) (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)),
      IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW) →
      specP d.QW x ≠ 1 → ∀ χ : CentralCharOn d, DescentDecomposition ψ d hx χ) :
    ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ (x : ↥(GSpin d.QW)) (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)),
      IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW) →
      specP d.QW x ≠ 1 →
      (∀ (χ' : CentralCharOn (d.restrictFix x hx)) (θ' : ↥(d.restrictFix x hx).G → ℂ),
        θ' ∈ QC (d.restrictFix x hx) χ' →
        ∃ L : ℂ, Tendsto (mGeomS ψ (d.restrictFix x hx) θ') (𝓝[>] (0 : ℝ)) (𝓝 L)) →
      ∀ χ : CentralCharOn d, ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ d.diag x ∈ Ω ∧
        ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0) →
          ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) :=
  fun d hW hV x hx hss h1 hIH χ =>
    exists_good_nhd_of_descentDecomposition ψ d hx hIH (hD d hW hV x hx hss h1 χ)

/-- **Thesis Prop 12.1.1(i) from the descent decomposition and (S2), (S3)**:
`tendsto_mGeomS_of_mem_QC_of_steps` with (S1) supplied by `step_S1_of_descentDecomposition`. -/
theorem tendsto_mGeomS_of_mem_QC_of_descent
    (hD : ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ (x : ↥(GSpin d.QW)) (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)),
      IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW) →
      specP d.QW x ≠ 1 → ∀ χ : CentralCharOn d, DescentDecomposition ψ d hx χ)
    (S2 : ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ χ : CentralCharOn d,
      (∀ θ ∈ QC d χ, VanishesNearOne d θ →
        ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L)) →
      ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ (1 : ↥d.G) ∈ Ω ∧
        ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0) →
          ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L))
    (S3 : ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ (χ : CentralCharOn d), ∀ θ ∈ QC d χ, ∀ U₀ : Set ↥d.G,
      (∀ g ∈ U₀, g ∈ regularSet d.G d.lie → θ g = 0) →
      (∀ x : ↥(GSpin d.QW), IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW) →
        (¬ ∃ (a : ↥d.AG) (y : ↥d.G), U₀ ∈ 𝓝 (((a : ↥d.G))⁻¹ * (y * d.diag x * y⁻¹))) →
        ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ d.diag x ∈ Ω ∧
          ∀ θ' ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ' g = 0) →
            ∃ L : ℂ, Tendsto (mGeomS ψ d θ') (𝓝[>] (0 : ℝ)) (𝓝 L)) →
      ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L))
    (d : GGPData F) {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ) :
    ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) :=
  tendsto_mGeomS_of_mem_QC_of_steps ψ (step_S1_of_descentDecomposition ψ hD) S2 S3 d hθ

end GSpinGGP
