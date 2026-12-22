/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.SemisimpleNbhd
import GSpinGGP.GGP.TorusEmbed
import GSpinGGP.Foundations.GSpinConj

/-!
# The centralizer of `diag x` as a product

Let `x ∈ GSpin(W)(F)` with `W'_x = ker(P(x) − 1)` nondegenerate, `d' = d.restrictFix x hx` the
GGP datum of `(W'_x, V'_x)`, `ι = fixEmbed : G'_x(F) → G(F)` and `T_x = torusOf x =
GSpin(W''_x)_x`.  The three factors `ι(G'_x)`, `T_x × 1` and `1 × incl(T_x)` of the centralizer
`G_x = Z_G(diag x)` commute elementwise, so

  `centProd : G'_x(F) × (T_x(F) × T_x(F)) → G(F)`, `(g', t₁, t₂) ↦ ι(g') · (t₁, incl t₂)`

is a homomorphism.  Its image is `G_x(F)` for `x` semisimple (`range_centProd`, from
`centralizer_diag_eq_of_isSS`), and its kernel is the antidiagonal copy of the centre
`F^× × F^×` (`centProd_eq_one_iff`).  This is the decomposition `G_x = G'_x × G''_x`,
`G''_x = H''_x × H''_x`, `H''_x = T_x`, of Thesis Prop 12.3.1 and Beuzart-Plessis, Astérisque 418,
(11.1.1) (p. 234), for `GSpin`: the two factors share the centre, so the product is taken modulo the
antidiagonal `F^× × F^×`.

* `commute_incl_fixMapV_of_mem_torusOf`, `commute_fixEmbed_pair_incl`: the factors commute.
* `centProd`, `centProd_apply`.
* `range_centProd`, `grpCentralizer_diag_eq_map_range_centProd`: `centProd` is onto
  `Z_G(diag x)(F)`.
* `exists_eq_scalarGSpin_of_fixMapV_mem_incl_torusOf`: `μ_V(GSpin(V'_x)) ∩ incl(T_x)` is the
  scalars.
* `centProd_eq_one_iff`: the kernel; `fixEmbed_eq_centProd`.
* `commute_fst_of_commute_centProd`, `commute_snd_of_commute_centProd`: an element commuting with
  `centProd (a, 1, 1)` (resp. `centProd (1, t)`) has a first (resp. torus) component commuting with
  `a` (resp. `t`).
* `mem_N_of_map_mem_N`: `V'_x ↪ V` reflects the unipotent radical (converse of `map_mem_N`).
* `exists_eq_scalarGSpin_of_fixMapV_mul_incl_mem_N`, `nPart_centProd`: the `N`-part of
  `ι(g') (t₁, incl t₂)` is `μ_V(nPart' g') incl(t₁⁻¹ t₂)`, and it lies in `N` only if `t₁⁻¹ t₂` is a
  scalar.
* `centralizer_diag_inf_H`: `Z_H(diag x)(F) = ι(H'_x(F)) · diag(T_x(F))` for semisimple `x`
  (`H_x = H'_x × H''_x`).
-/

noncomputable section

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- Elements of `incl(T_x)` commute with the image of `GSpin(V'_x)` in `GSpin(V)` (they fix
`V'_x = W'_x ⊕ Z` pointwise). -/
theorem commute_incl_fixMapV_of_mem_torusOf {t : ↥(GSpin d.QW)} (ht : t ∈ d.torusOf x)
    (b : ↥(GSpin (d.restrictFix x hx).QV)) :
    Commute (d.incl t) (GSpin.map (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV b) :=
  GSpin.commute_map_of_specP_eq _ _ (fun v => by
    rw [fixIsoV_apply, specP_incl_apply, ht.2 _ (d.fixIsoW_mem x v.1)]) b

/-- **`ι(G'_x)` commutes with `T_x × incl(T_x)`**: `ι(g')` commutes with `(t₁, incl t₂)` for
`t₁, t₂ ∈ T_x`. -/
theorem commute_fixEmbed_pair_incl (g' : ↥(d.restrictFix x hx).G) {t₁ t₂ : ↥(GSpin d.QW)}
    (ht₁ : t₁ ∈ d.torusOf x) (ht₂ : t₂ ∈ d.torusOf x) :
    Commute (d.fixEmbed hx g') (d.pair (t₁, d.incl t₂)) := by
  refine d.G_ext ?_ ?_
  · simp only [map_mul, fst_fixEmbed]
    exact ((d.commute_fixMap_of_mem_torusOf hx ht₁ _).symm).eq
  · simp only [map_mul, snd_fixEmbed]
    exact ((d.commute_incl_fixMapV_of_mem_torusOf hx ht₂ _).symm).eq

/-- `T_x × T_x → G(F)`, `(t₁, t₂) ↦ (t₁, incl t₂)`: the factor `G''_x = H''_x × H''_x`. -/
def torusPairHom : ↥(d.torusOf x) × ↥(d.torusOf x) →* ↥d.G :=
  d.pair.comp (((d.torusOf x).subtype).prodMap (d.incl.comp (d.torusOf x).subtype))

@[simp] theorem torusPairHom_apply (p : ↥(d.torusOf x) × ↥(d.torusOf x)) :
    d.torusPairHom p = d.pair ((p.1 : ↥(GSpin d.QW)), d.incl (p.2 : ↥(GSpin d.QW))) := rfl

theorem commute_fixEmbed_torusPairHom (g' : ↥(d.restrictFix x hx).G)
    (p : ↥(d.torusOf x) × ↥(d.torusOf x)) :
    Commute (d.fixEmbed hx g') (d.torusPairHom p) :=
  d.commute_fixEmbed_pair_incl hx g' p.1.property p.2.property

/-- **The product map onto the centralizer of `diag x`**:
`G'_x(F) × (T_x(F) × T_x(F)) → G(F)`, `(g', t₁, t₂) ↦ ι(g') · (t₁, incl t₂)` (Thesis
Prop 12.3.1, `G_x = G'_x × G''_x`; BP Astérisque 418, (11.1.1)). -/
def centProd : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)) →* ↥d.G :=
  (d.fixEmbed hx).noncommCoprod d.torusPairHom (d.commute_fixEmbed_torusPairHom hx)

theorem centProd_apply (g' : ↥(d.restrictFix x hx).G) (p : ↥(d.torusOf x) × ↥(d.torusOf x)) :
    d.centProd hx (g', p) =
      d.fixEmbed hx g' * d.pair ((p.1 : ↥(GSpin d.QW)), d.incl (p.2 : ↥(GSpin d.QW))) := rfl

/-- The `W`-component of `centProd (g', t₁, t₂)` is `μ_W(g'_W) · t₁`. -/
theorem fst_centProd (g' : ↥(d.restrictFix x hx).G) (t₁ t₂ : ↥(d.torusOf x)) :
    d.fst (d.centProd hx (g', (t₁, t₂))) =
      GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg ((d.restrictFix x hx).fst g') *
        (t₁ : ↥(GSpin d.QW)) := by
  rw [centProd_apply, map_mul, fst_fixEmbed, fst_pair]

/-- The `V`-component of `centProd (g', t₁, t₂)` is `μ_V(g'_V) · incl t₂`. -/
theorem snd_centProd (g' : ↥(d.restrictFix x hx).G) (t₁ t₂ : ↥(d.torusOf x)) :
    d.snd (d.centProd hx (g', (t₁, t₂))) =
      GSpin.map (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV ((d.restrictFix x hx).snd g') *
        d.incl (t₂ : ↥(GSpin d.QW)) := by
  rw [centProd_apply, map_mul, snd_fixEmbed, snd_pair]

/-- The range of `torusPairHom` is `(T_x × 1) ⊔ (1 × incl(T_x))`. -/
theorem range_torusPairHom :
    (d.torusPairHom (x := x)).range =
      (d.torusOf x).map (d.pair.comp (MonoidHom.inl _ _)) ⊔
        ((d.torusOf x).map d.incl).map d.inr := by
  apply le_antisymm
  · rintro _ ⟨p, rfl⟩
    have e : d.torusPairHom p = d.pair ((p.1 : ↥(GSpin d.QW)), 1) *
        d.inr (d.incl (p.2 : ↥(GSpin d.QW))) := by
      rw [torusPairHom_apply, inr, MonoidHom.comp_apply, ← map_mul]
      simp
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨p.1, p.1.property, rfl⟩)
      (Subgroup.mem_sup_right ⟨d.incl p.2, ⟨p.2, p.2.property, rfl⟩, rfl⟩)
  · refine sup_le ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨(⟨t, ht⟩, 1), by simp [torusPairHom_apply]⟩
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨(1, ⟨t, ht⟩), by simp [torusPairHom_apply, inr]⟩

/-- **`centProd` is onto the centralizer**: for semisimple `x`,
`Z_G(diag x)(F) = ι(G'_x(F)) · (T_x(F) × incl T_x(F))` (`centralizer_diag_eq_of_isSS`). -/
theorem range_centProd (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    (d.centProd hx).range = Subgroup.centralizer {d.diag x} := by
  rw [centProd, MonoidHom.noncommCoprod_range, range_torusPairHom,
    d.centralizer_diag_eq_of_isSS hx hss, sup_assoc]

/-- `range_centProd` for the generic centralizer `grpCentralizer d.G (diag x)` of
`Foundations/LocalGroups` (the group `G_x(F) = Z_G(x)(F)` used with `lieCentralizer d.lie (diag x)`
for quasi-characters and good neighbourhoods at `diag x`). -/
theorem grpCentralizer_diag_eq_map_range_centProd
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    grpCentralizer d.G ((d.diag x : ↥d.G) : d.ambientˣ) = (d.centProd hx).range.map d.G.subtype := by
  rw [d.range_centProd hx hss]
  ext g
  constructor
  · rintro ⟨hgG, hgc⟩
    refine ⟨⟨g, hgG⟩, Subgroup.mem_centralizer_singleton_iff.mpr
      (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp hgc)), rfl⟩
  · rintro ⟨g', hg', rfl⟩
    exact ⟨g'.property, Subgroup.mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp hg'))⟩

/-- **The kernel of `centProd`** is the antidiagonal centre: `ι(g') (t₁, incl t₂) = 1` iff
`g' = (c₁, c₂)` is central in `G'_x` and `t₁ = c₁⁻¹`, `t₂ = c₂⁻¹` are scalars. -/
theorem centProd_eq_one_iff (g' : ↥(d.restrictFix x hx).G)
    (p : ↥(d.torusOf x) × ↥(d.torusOf x)) :
    d.centProd hx (g', p) = 1 ↔ ∃ c₁ c₂ : Fˣ, g' = (d.restrictFix x hx).scalarPair c₁ c₂ ∧
      (p.1 : ↥(GSpin d.QW)) = scalarGSpin d.QW c₁⁻¹ ∧
      (p.2 : ↥(GSpin d.QW)) = scalarGSpin d.QW c₂⁻¹ := by
  constructor
  · intro h
    have h1 := congrArg d.fst h
    have h2 := congrArg d.snd h
    rw [centProd_apply, map_mul, map_one, fst_fixEmbed] at h1
    rw [centProd_apply, map_mul, map_one, snd_fixEmbed] at h2
    change _ * (p.1 : ↥(GSpin d.QW)) = 1 at h1
    change _ * d.incl (p.2 : ↥(GSpin d.QW)) = 1 at h2
    -- the `W`-component
    have e1 : GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg ((d.restrictFix x hx).fst g') =
        (p.1 : ↥(GSpin d.QW))⁻¹ := eq_inv_of_mul_eq_one_left h1
    obtain ⟨c₁, hc₁⟩ := d.exists_eq_scalarGSpin_of_fixMap_mem_torusOf hx _
      (e1 ▸ (d.torusOf x).inv_mem p.1.property)
    -- the `V`-component
    have e2 : GSpin.map (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV
        ((d.restrictFix x hx).snd g') = (d.incl (p.2 : ↥(GSpin d.QW)))⁻¹ :=
      eq_inv_of_mul_eq_one_left h2
    obtain ⟨c₂, hc₂⟩ := GSpin.exists_eq_scalarGSpin_of_specP_map_eq (d.fixIsoV hx)
      (d.restrictFix x hx).nondeg_QV _ (fun v => by
      rw [e2, ← map_inv, fixIsoV_apply, specP_incl_apply,
        ((d.torusOf x).inv_mem p.2.property).2 _ (d.fixIsoW_mem x v.1)])
    refine ⟨c₁, c₂, (d.restrictFix x hx).G_ext ?_ ?_, ?_, ?_⟩
    · rw [hc₁]; rfl
    · rw [hc₂]; rfl
    · rw [hc₁, map_scalarGSpin] at e1
      rw [map_inv, e1, inv_inv]
    · rw [hc₂, map_scalarGSpin, ← incl_scalarGSpin] at e2
      apply d.incl_injective
      rw [map_inv, map_inv, e2, inv_inv]
  · rintro ⟨c₁, c₂, rfl, h1, h2⟩
    refine d.G_ext ?_ ?_
    · rw [centProd_apply, map_mul, map_one, fst_fixEmbed]
      change GSpin.map _ _ (scalarGSpin _ c₁) * (p.1 : ↥(GSpin d.QW)) = 1
      rw [map_scalarGSpin, h1, ← map_mul, mul_inv_cancel, map_one]
    · rw [centProd_apply, map_mul, map_one, snd_fixEmbed]
      change GSpin.map _ _ (scalarGSpin _ c₂) * d.incl (p.2 : ↥(GSpin d.QW)) = 1
      rw [map_scalarGSpin, h2, incl_scalarGSpin, ← map_mul, mul_inv_cancel, map_one]

/-- `fixEmbed g' = centProd (g', 1, 1)`. -/
theorem fixEmbed_eq_centProd (g' : ↥(d.restrictFix x hx).G) :
    d.fixEmbed hx g' = d.centProd hx (g', 1) := by
  rw [centProd_apply]
  simp [← Prod.one_eq_mk]

/-- **Commuting `centProd`-images with a `G'_x`-factor**: if `centProd q` commutes with
`centProd (a, 1, 1)`, then `q.1` commutes with `a`.  The commutator of the preimages lies in the
kernel of `centProd` (`centProd_eq_one_iff`); its torus components are `1`, so its scalars are
`1`. -/
theorem commute_fst_of_commute_centProd
    (q : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)))
    (a : ↥(d.restrictFix x hx).G) (h : Commute (d.centProd hx q) (d.centProd hx (a, 1))) :
    Commute q.1 a := by
  have h1 : d.centProd hx (q * (a, 1) * q⁻¹ * (a, 1)⁻¹) = 1 := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, h.eq, mul_inv_cancel_right, mul_inv_cancel]
  obtain ⟨c₁, c₂, hc, h₁, h₂⟩ := (d.centProd_eq_one_iff hx _ _).1 h1
  simp only [Prod.fst_mul, Prod.fst_inv, Prod.snd_mul, Prod.snd_inv, Prod.snd_one, mul_one,
    inv_one, mul_inv_cancel, OneMemClass.coe_one] at hc h₁ h₂
  obtain rfl : c₁ = 1 := inv_eq_one.1 (scalarGSpin_injective _ (h₁.symm.trans (map_one _).symm))
  obtain rfl : c₂ = 1 := inv_eq_one.1 (scalarGSpin_injective _ (h₂.symm.trans (map_one _).symm))
  have hc1 : q.1 * a * q.1⁻¹ * a⁻¹ = 1 := by
    rw [hc, GGPData.scalarPair, map_one, map_one, ← Prod.one_eq_mk, map_one]
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hc1
  exact hc1

/-- **Commuting `centProd`-images with a `T_x × T_x`-factor**: if `centProd q` commutes with
`centProd (1, t)`, then `q.2` commutes with `t`.  The commutator of the preimages lies in the
kernel of `centProd`; its `G'_x`-component is `1`, so its scalars are `1`. -/
theorem commute_snd_of_commute_centProd
    (q : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)))
    (t : ↥(d.torusOf x) × ↥(d.torusOf x)) (h : Commute (d.centProd hx q) (d.centProd hx (1, t))) :
    Commute q.2 t := by
  have h1 : d.centProd hx (q * (1, t) * q⁻¹ * (1, t)⁻¹) = 1 := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, h.eq, mul_inv_cancel_right, mul_inv_cancel]
  obtain ⟨c₁, c₂, hc, h₁, h₂⟩ := (d.centProd_eq_one_iff hx _ _).1 h1
  simp only [Prod.fst_mul, Prod.fst_inv, mul_one, inv_one, mul_inv_cancel] at hc
  have e₁ := congrArg (d.restrictFix x hx).fst hc
  have e₂ := congrArg (d.restrictFix x hx).snd hc
  rw [map_one, GGPData.scalarPair, fst_pair] at e₁
  rw [map_one, GGPData.scalarPair, snd_pair] at e₂
  obtain rfl : c₁ = 1 := scalarGSpin_injective _ (e₁.symm.trans (map_one _).symm)
  obtain rfl : c₂ = 1 := scalarGSpin_injective _ (e₂.symm.trans (map_one _).symm)
  rw [inv_one, map_one] at h₁ h₂
  have hc2 : q.2 * t * q.2⁻¹ * t⁻¹ = 1 := Prod.ext (Subtype.ext (by simpa using h₁))
    (Subtype.ext (by simpa using h₂))
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hc2
  exact hc2

/-! ## The centralizer of `diag x` in `H` -/

/-- **The `T_x`-part of an element of `H ∩ G_x` is diagonal modulo scalars**: if
`μ_V(m) · incl(s) ∈ N` with `s ∈ T_x`, then `s` is a scalar.  For `w ⊥ W'_x` the element acts on
`(w, 0) ∈ W ⊆ Z_r^⊥` as `P(s)`, and `N` acts trivially on `Z_r^⊥` modulo `Z_r ⊆ Z`; so `P(s)`
fixes `(W'_x)^⊥` as well as `W'_x`. -/
theorem exists_eq_scalarGSpin_of_fixMapV_mul_incl_mem_N (m : ↥(GSpin (d.restrictFix x hx).QV))
    {s : ↥(GSpin d.QW)} (hs : s ∈ d.torusOf x)
    (h : GSpin.map (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV m * d.incl s ∈ d.N) :
    ∃ c : Fˣ, s = scalarGSpin d.QW c := by
  obtain ⟨-, -, h2, -⟩ := h
  have hfix : ∀ w', specP d.QW s (d.fixIsoW x w') = d.fixIsoW x w' := fun w' =>
    hs.2 _ (d.fixIsoW_mem x w')
  -- `P(s)` fixes the orthogonal complement of `W'_x`
  have horth : ∀ w : Fin d.m → F, (∀ w', QuadraticMap.polar d.QW (d.fixIsoW x w') w = 0) →
      specP d.QW s w = w := by
    intro w hw
    have hsw : ∀ v : (d.restrictFix x hx).V,
        QuadraticMap.polar d.QV (d.fixIsoV hx v) (specP d.QW s w, 0) = 0 := by
      intro v
      rw [polar_eq_two_mul_bform, bform_prod, fixIsoV_apply]
      change 2 * (bform d.QW (d.fixIsoW x v.1) (specP d.QW s w) + bform d.QZ v.2 0) = 0
      rw [map_zero, add_zero, ← hfix v.1, bform_specP, ← polar_eq_two_mul_bform]
      exact hw v.1
    have hZ : ((w, 0) : d.V) ∈ (bform d.QV).orthogonal d.flag.top := by
      intro t ht
      change bform d.QV t (w, 0) = 0
      rw [bform_prod, (d.span_flag_le _ ht).1]
      simp
    have := h2 _ hZ
    rw [specP_mul_apply, specP_incl_apply, specP_map_apply_of_orth _ _ _ hsw] at this
    have h1 := (d.span_flag_le _ this).1
    simpa [sub_eq_zero] using h1
  have hP : specP d.QW s = 1 := by
    refine LinearEquiv.ext fun w => ?_
    obtain ⟨w₁, u, rfl, hu⟩ := exists_orthogonal_decomp (d.fixIsoW x)
      (d.restrictFix x hx).nondeg w
    rw [map_add, hfix, horth u hu]
    rfl
  have hk : s ∈ (specP d.QW).ker := hP
  rw [ker_specP d.nondeg] at hk
  obtain ⟨c, hc⟩ := hk
  exact ⟨c, hc.symm⟩

/-- `N`-part of a point of the centralizer: `nPart(ι(g') (t₁, incl t₂)) = μ_V(nPart' g') ·
incl(t₁⁻¹ t₂)`. -/
theorem nPart_centProd (g' : ↥(d.restrictFix x hx).G) (p : ↥(d.torusOf x) × ↥(d.torusOf x)) :
    d.nPart (d.centProd hx (g', p)) =
      GSpin.map (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV ((d.restrictFix x hx).nPart g') *
        d.incl ((p.1 : ↥(GSpin d.QW))⁻¹ * p.2) := by
  have hc := d.commute_incl_fixMapV_of_mem_torusOf hx ((d.torusOf x).inv_mem p.1.property)
    ((d.restrictFix x hx).nPart g')
  have e1 : d.fst (d.centProd hx (g', p)) =
      GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg ((d.restrictFix x hx).fst g') *
        (p.1 : ↥(GSpin d.QW)) := by
    rw [centProd_apply, map_mul, fst_fixEmbed]; rfl
  have e2 : d.snd (d.centProd hx (g', p)) =
      GSpin.map (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV ((d.restrictFix x hx).snd g') *
        d.incl (p.2 : ↥(GSpin d.QW)) := by
    rw [centProd_apply, map_mul, snd_fixEmbed]; rfl
  have key : ∀ A B P Q : ↥(GSpin d.QV), Commute P⁻¹ (A⁻¹ * B) →
      (A * P)⁻¹ * (B * Q) = A⁻¹ * B * (P⁻¹ * Q) := by
    intro A B P Q h
    rw [mul_inv_rev]
    calc P⁻¹ * A⁻¹ * (B * Q) = (P⁻¹ * (A⁻¹ * B)) * Q := by group
      _ = ((A⁻¹ * B) * P⁻¹) * Q := by rw [h.eq]
      _ = _ := by group
  rw [nPart, map_mul, map_inv] at hc
  rw [nPart, e1, e2, map_mul, incl_map_fixIsoW, nPart, map_mul, map_inv, map_mul, map_inv]
  exact key _ _ _ _ hc

/-- **An element of `G_x ∩ H`**: if `ι(g') (t₁, incl t₂) ∈ H`, then `t₂ = t₁ c` for a scalar
`c` (`exists_eq_scalarGSpin_of_fixMapV_mul_incl_mem_N`), `g' (1, c) ∈ H'_x`
(`mem_N_of_map_mem_N`), and `ι(g') (t₁, incl t₂) = ι(g' (1, c)) diag t₁`. -/
theorem exists_centProd_eq_fixEmbed_mul_diag (g' : ↥(d.restrictFix x hx).G)
    (p : ↥(d.torusOf x) × ↥(d.torusOf x)) (hgH : d.centProd hx (g', p) ∈ d.H) :
    ∃ c : Fˣ, (p.2 : ↥(GSpin d.QW)) = p.1 * scalarGSpin d.QW c ∧
      g' * (d.restrictFix x hx).scalarPair 1 c ∈ (d.restrictFix x hx).H ∧
      d.centProd hx (g', p) = d.fixEmbed hx (g' * (d.restrictFix x hx).scalarPair 1 c) *
        d.diag (p.1 : ↥(GSpin d.QW)) := by
  have hN : d.nPart (d.centProd hx (g', p)) ∈ d.N := hgH
  rw [nPart_centProd] at hN
  obtain ⟨c, hc⟩ := d.exists_eq_scalarGSpin_of_fixMapV_mul_incl_mem_N hx _
    ((d.torusOf x).mul_mem ((d.torusOf x).inv_mem p.1.property) p.2.property) hN
  set h' := g' * (d.restrictFix x hx).scalarPair 1 c with hh'def
  have hnh' : (d.restrictFix x hx).nPart h' =
      (d.restrictFix x hx).nPart g' * scalarGSpin _ c := by
    have e1 : (d.restrictFix x hx).fst ((d.restrictFix x hx).scalarPair 1 c) = 1 := by
      change scalarGSpin _ 1 = 1
      exact map_one _
    have e2 : (d.restrictFix x hx).snd ((d.restrictFix x hx).scalarPair 1 c) =
        scalarGSpin _ c := rfl
    rw [hh'def, nPart, nPart, map_mul (d.restrictFix x hx).fst, map_mul (d.restrictFix x hx).snd,
      e1, e2, mul_one, ← mul_assoc]
  have hh' : h' ∈ (d.restrictFix x hx).H := by
    change (d.restrictFix x hx).nPart h' ∈ (d.restrictFix x hx).N
    apply d.mem_N_of_map_mem_N hx
    rw [hnh', map_mul, map_scalarGSpin, ← incl_scalarGSpin, ← hc]
    exact hN
  have e : d.centProd hx (g', p) = d.fixEmbed hx h' * d.diag (p.1 : ↥(GSpin d.QW)) := by
    have ht₂ : (p.2 : ↥(GSpin d.QW)) = p.1 * scalarGSpin d.QW c := by
      rw [← hc, mul_inv_cancel_left]
    refine d.G_ext ?_ ?_
    · rw [centProd_apply, map_mul, map_mul, map_mul, map_mul]
      change _ * (p.1 : ↥(GSpin d.QW)) =
        _ * GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg (scalarGSpin _ 1) *
          (p.1 : ↥(GSpin d.QW))
      rw [map_one, map_one, mul_one]
    · rw [centProd_apply, map_mul, map_mul, map_mul, map_mul]
      change _ * d.incl (p.2 : ↥(GSpin d.QW)) =
        _ * GSpin.map (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV (scalarGSpin _ c) *
          d.incl (p.1 : ↥(GSpin d.QW))
      rw [map_scalarGSpin, ht₂, map_mul, incl_scalarGSpin, mul_assoc,
        (scalarGSpin_commute d.QV c _).eq]
  exact ⟨c, by rw [← hc, mul_inv_cancel_left], hh', e⟩

/-- **The centralizer of `diag x` in `H`** (Thesis Prop 12.3.1, `H_x = H'_x × H''_x`; BP
Astérisque 418, (11.1.1)): for semisimple `x`, `Z_H(diag x)(F) = ι(H'_x(F)) · diag(T_x(F))`.
An element `ι(g') (t₁, incl t₂)` of `G_x ∩ H` has `t₁⁻¹ t₂ = c` scalar
(`exists_eq_scalarGSpin_of_fixMapV_mul_incl_mem_N`), and then equals `ι(g' (1, c)) diag t₁` with
`g' (1, c) ∈ H'_x` (`mem_N_of_map_mem_N`). -/
theorem centralizer_diag_inf_H
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    Subgroup.centralizer {d.diag x} ⊓ d.H =
      (d.restrictFix x hx).H.map (d.fixEmbed hx) ⊔ (d.torusOf x).map d.diag := by
  apply le_antisymm
  · rintro g ⟨hgc, hgH⟩
    rw [← d.range_centProd hx hss] at hgc
    obtain ⟨⟨g', p⟩, rfl⟩ := hgc
    obtain ⟨c, -, hh', e⟩ := d.exists_centProd_eq_fixEmbed_mul_diag hx g' p hgH
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨_, hh', rfl⟩)
      (Subgroup.mem_sup_right ⟨p.1, p.1.property, rfl⟩)
  · refine sup_le ?_ ?_
    · rintro _ ⟨h', hh', rfl⟩
      exact ⟨Subgroup.mem_centralizer_singleton_iff.mpr (d.fixEmbed_commute_diag hx h'),
        d.fixEmbed_H hx hh'⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr ?_, ?_⟩
      · exact (Commute.map (show Commute t x from Subgroup.mem_centralizer_singleton_iff.mp ht.1)
          d.diag)
      · change d.nPart (d.diag t) ∈ d.N
        rw [show d.nPart (d.diag t) = 1 from inv_mul_cancel _]
        exact d.N.one_mem

end GGPData

end GSpinGGP
