/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.DiagCentralizer
import GSpinGGP.GGP.TorusEmbed
import GSpinGGP.Foundations.GSpinConj

/-!
# Conjugating the factors of `G_x` by `Z̃_G(diag x)`

Let `x ∈ GSpin(W)(F)` and `w ∈ G(F)` with `w (diag x) w⁻¹ = (ε₁, ε₂) diag x` for scalars `εᵢ`
(the elements of `Z̃_G(diag x)`, `exists_sign_of_mem_centralizerModAG_diag`).  Since `P` kills the
scalars, `P(w₁)` commutes with `P(x)` and `P(w₂)` with `P(incl x)`, so `w` preserves the fixed
spaces `W'_x`, `V'_x = W'_x ⊕ Z` and their orthogonals.  Hence conjugation by `w` maps each factor
of `G_x = ι(G'_x) · (T_x × incl T_x)` into itself:

* `exists_fixEmbed_eq_conj`: `w ι(g') w⁻¹ = ι(h')` for some `h' ∈ G'_x(F)`;
* `conj_mem_torusOf_of_conj_eq`: `u t u⁻¹ ∈ T_x` for `t ∈ T_x`, `u x u⁻¹ = c x`;
* `exists_incl_eq_conj`: `v incl(t) v⁻¹ = incl(u)` with `u ∈ T_x`, for `v incl(x) v⁻¹ = c incl(x)`.

General forms: `conj_mem_centralizer_inf_fixerOf` (the group `Z(y) ∩ fixer(V'_y)` is normalized by
`g` with `g y g⁻¹ = c y`) and `exists_map_eq_conj_map` (the image of `GSpin.map j` is normalized
when `j` has image `V'_y`, `mem_range_map_of_fixes_orth`).
-/

namespace GSpinGGP

section General

variable {K : Type*} [Field K] [Invertible (2 : K)]

/-- **`Z(y) ∩ fixer(V'_y)` is normalized by every `g` with `g y g⁻¹ = c y`**, `c` a scalar. -/
theorem conj_mem_centralizer_inf_fixerOf {F : Type*} [NontriviallyNormedField F] [LocalField F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {g y t : GSpin Q} {c : Fˣ} (h : g * y * g⁻¹ = scalarGSpin Q c * y)
    (ht : t ∈ Subgroup.centralizer {y} ⊓ fixerOf Q (fixedSub y)) :
    g * t * g⁻¹ ∈ Subgroup.centralizer {y} ⊓ fixerOf Q (fixedSub y) := by
  obtain ⟨htc, htf⟩ := ht
  have hty : t * y = y * t := Subgroup.mem_centralizer_singleton_iff.mp htc
  refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr ?_, fun v hv => ?_⟩
  · have e : (g * t * g⁻¹) * (g * y * g⁻¹) = (g * y * g⁻¹) * (g * t * g⁻¹) := by
      calc (g * t * g⁻¹) * (g * y * g⁻¹) = g * (t * y) * g⁻¹ := by group
        _ = g * (y * t) * g⁻¹ := by rw [hty]
        _ = _ := by group
    rw [h] at e
    have hc := scalarGSpin_commute Q c (g * t * g⁻¹)
    refine mul_left_cancel (a := scalarGSpin Q c) ?_
    calc scalarGSpin Q c * (g * t * g⁻¹ * y) = (scalarGSpin Q c * (g * t * g⁻¹)) * y := by group
      _ = (g * t * g⁻¹) * (scalarGSpin Q c * y) := by rw [hc.eq]; group
      _ = scalarGSpin Q c * (y * (g * t * g⁻¹)) := by rw [e]; group
  · have hP := specP_inv_conj_eq_of_specP_conj (specP_conj_eq_of_eq_scalarGSpin_mul h)
    have hv' := specP_mem_fixedSub_of_specP_conj hP hv
    rw [specP_mul_apply, specP_mul_apply, htf _ hv', specP_inv_apply_apply]

/-- **The image of `GSpin.map j` is normalized by `g`** when `j(V₁) = V'_y` and
`P(g y g⁻¹) = P(y)`: `g μ(a) g⁻¹` acts trivially on `j(V₁)^⊥` (`P(g)` preserves `V'_y`), so it lies
in the image of `μ` (`mem_range_map_of_fixes_orth`). -/
theorem exists_map_eq_conj_map {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [FiniteDimensional K V₁] [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂} (hQ₂ : IsNondeg Q₂) (j : Q₁ →qᵢ Q₂)
    (hj : IsNondeg Q₁) {g y : GSpin Q₂} (h : specP Q₂ (g * y * g⁻¹) = specP Q₂ y)
    (hr : ∀ v, v ∈ fixedSub y ↔ ∃ w, j w = v) (a : GSpin Q₁) :
    ∃ b, g * GSpin.map j hj a * g⁻¹ = GSpin.map j hj b := by
  have hP := specP_inv_conj_eq_of_specP_conj h
  obtain ⟨b, hb⟩ := mem_range_map_of_fixes_orth hQ₂ j hj (g := g * GSpin.map j hj a * g⁻¹)
    fun u hu => by
      have horth : ∀ w, QuadraticMap.polar Q₂ (j w) (specP Q₂ g⁻¹ u) = 0 := by
        intro w
        have hmem : j w ∈ ({v | v ∈ fixedSub y} : Set V₂) := (hr _).2 ⟨w, rfl⟩
        refine polar_specP_eq_zero_of_forall g⁻¹ (S := {v | v ∈ fixedSub y}) (fun v hv => ?_)
          _ hmem
        obtain ⟨w', hw'⟩ := (hr _).1 (specP_mem_fixedSub_of_specP_conj (g := g⁻¹⁻¹)
          (by rw [inv_inv]; exact h) hv)
        rw [← hw']
        exact hu w'
      rw [specP_mul_apply, specP_mul_apply, specP_map_apply_of_orth j hj a horth,
        specP_inv_apply_apply]
  exact ⟨b, hb.symm⟩

end General

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)}

/-- `W'_x` is the image of `W'_x ↪ W`. -/
theorem mem_fixedSub_iff_exists_fixIsoW {v : Fin d.m → F} :
    v ∈ fixedSub x ↔ ∃ w, d.fixIsoW x w = v :=
  ⟨fun hv => d.fixIsoW_surj x hv, fun ⟨_, hw⟩ => hw ▸ d.fixIsoW_mem x _⟩

/-- `V'_{incl x} = W'_x ⊕ Z` is the image of `V'_x ↪ V`. -/
theorem mem_fixedSub_incl_iff_exists_fixIsoV (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    {v : d.V} : v ∈ fixedSub (d.incl x) ↔ ∃ w, d.fixIsoV hx w = v := by
  obtain ⟨v₁, v₂⟩ := v
  have e : v₁ ∈ fixedSub x ↔ (v₁, v₂) ∈ fixedSub (d.incl x) := by
    rw [GSpinGGP.mem_fixedSub_iff, GSpinGGP.mem_fixedSub_iff]
    change specP d.QW x v₁ = v₁ ↔ specP d.QV (d.incl x) (v₁, v₂) = (v₁, v₂)
    rw [specP_incl_apply]
    exact ⟨fun h => by rw [h], fun h => congrArg Prod.fst h⟩
  rw [← e, mem_fixedSub_iff_exists_fixIsoW]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨(w, v₂), by rw [fixIsoV_apply, hw]⟩
  · rintro ⟨w, hw⟩
    exact ⟨w.1, congrArg Prod.fst hw⟩

/-- **`T_x` is normalized by `u` with `u x u⁻¹ = c x`**. -/
theorem conj_mem_torusOf_of_conj_eq {u t : ↥(GSpin d.QW)} {c : Fˣ}
    (h : u * x * u⁻¹ = scalarGSpin d.QW c * x) (ht : t ∈ d.torusOf x) :
    u * t * u⁻¹ ∈ d.torusOf x :=
  conj_mem_centralizer_inf_fixerOf h ht

/-- **`incl(T_x)` is normalized by `v ∈ GSpin(V)` with `v incl(x) v⁻¹ = c incl(x)`**:
`incl(T_x) = Z(incl x) ∩ fixer(V'_{incl x})` (`torusOf_map`-type identity
`centralizer_inf_fixerOf_map`). -/
theorem exists_incl_eq_conj {v : ↥(GSpin d.QV)} {c : Fˣ}
    (h : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) {t : ↥(GSpin d.QW)}
    (ht : t ∈ d.torusOf x) : ∃ u ∈ d.torusOf x, v * d.incl t * v⁻¹ = d.incl u := by
  have key := centralizer_inf_fixerOf_map d.nondeg_QV (QuadraticMap.Isometry.inl d.QW d.QZ)
    d.nondeg x
  have hmem : d.incl t ∈ Subgroup.centralizer {d.incl x} ⊓ fixerOf d.QV (fixedSub (d.incl x)) :=
    key ▸ ⟨t, ht, rfl⟩
  have hconj := conj_mem_centralizer_inf_fixerOf h hmem
  rw [show d.incl x = GSpin.map (QuadraticMap.Isometry.inl d.QW d.QZ) d.nondeg x from rfl,
    key] at hconj
  obtain ⟨u, hu, e⟩ := hconj
  exact ⟨u, hu, e.symm⟩

variable (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- **`ι(G'_x)` is normalized by `w` with `w (diag x) w⁻¹ = (c₁, c₂) diag x`**: on each factor,
`exists_map_eq_conj_map` for `W'_x ↪ W` and `V'_x ↪ V`. -/
theorem exists_fixEmbed_eq_conj {w : ↥d.G} {c₁ c₂ : Fˣ}
    (h : w * d.diag x * w⁻¹ = d.scalarPair c₁ c₂ * d.diag x) (g' : ↥(d.restrictFix x hx).G) :
    ∃ h' : ↥(d.restrictFix x hx).G, w * d.fixEmbed hx g' * w⁻¹ = d.fixEmbed hx h' := by
  have h1 := congrArg d.fst h
  have h2 := congrArg d.snd h
  simp only [map_mul, map_inv] at h1 h2
  change d.fst w * x * (d.fst w)⁻¹ = scalarGSpin d.QW c₁ * x at h1
  change d.snd w * d.incl x * (d.snd w)⁻¹ = scalarGSpin d.QV c₂ * d.incl x at h2
  obtain ⟨b₁, hb₁⟩ := exists_map_eq_conj_map d.nondeg (d.fixIsoW x) (d.restrictFix x hx).nondeg
    (specP_conj_eq_of_eq_scalarGSpin_mul h1) (fun _ => mem_fixedSub_iff_exists_fixIsoW)
    ((d.restrictFix x hx).fst g')
  obtain ⟨b₂, hb₂⟩ := exists_map_eq_conj_map d.nondeg_QV (d.fixIsoV hx)
    (d.restrictFix x hx).nondeg_QV (specP_conj_eq_of_eq_scalarGSpin_mul h2)
    (fun _ => mem_fixedSub_incl_iff_exists_fixIsoV hx) ((d.restrictFix x hx).snd g')
  refine ⟨(d.restrictFix x hx).pair (b₁, b₂), d.G_ext ?_ ?_⟩
  · simp only [map_mul, map_inv, fst_fixEmbed]
    exact hb₁
  · simp only [map_mul, map_inv, snd_fixEmbed]
    exact hb₂

end GGPData

end GSpinGGP
