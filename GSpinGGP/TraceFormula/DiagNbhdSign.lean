/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DiagNbhdProduct
import GSpinGGP.GGP.DiagSignTransport

/-!
# Product good domains at `diag x` stable under `Z̃_G(diag x)`

Let `x ∈ GSpin(W)(F)` be semisimple and `s = diag x`.  Since the centre of `G = GSpin(W) ×
GSpin(V)` is not compact, the descent at `s` is carried out on `A_G(F)`-stable sets, and the
group acting on the descended domain is `Z̃_G(s) = {w : w s w⁻¹ ∈ A_G(F) s}`
(`centralizerModAG`), which moves `s` by signs: `w s w⁻¹ = (ε₁, ε₂) s`, `εᵢ = ±1`
(`exists_sign_of_mem_centralizerModAG_diag`).  In Beuzart-Plessis, Astérisque 418, the group is
`Z_G(x)(F) = G_x(F)` (proof of Prop 11.6.1, p. 250); the twisted action below is the `GSpin`
form of it and is auxiliary.

* `IsDiagSignStable S`: `a⁻¹ w S w⁻¹ ⊆ S` whenever `w ∈ Z̃_G(s)`, `w s w⁻¹ = a s`.
* `IsDiagSignDomain hx Ω' Ω''`: the factors are stable under the maps induced by `Z̃_G(s)`:
  `w ι(Ω') w⁻¹ ⊆ ι(Ω')`, and `ε v incl(Ω'') v⁻¹ ⊆ incl(Ω'')` for `v ∈ GSpin(V)(F)` with
  `v incl(x) v⁻¹ = ε incl(x)`.  `IsDiagSignDomain.isDiagSignStable`: then `centProdSet Ω' Ω''` is
  sign stable (for `w = (w₁, w₂)` the `W`-factor map is the one of `v = incl(w₁)`).
* `IsDiagProductDomain.exists_isCompact`, `IsDiagProductDomain.finite_image_hcG(_left)`: `Ω_x` is
  relatively compact modulo `G_x(F)`-conjugation, and `H_G` (resp. `H_{G'_x}` on `Ω'`) takes
  finitely many values.
* `IsDiagProductDomain.of_subset`: shrinking the factors of a product good domain to smaller
  invariant open and closed sets containing `1`, `x` gives a product good domain.

The existence of sign stable product good domains is in `DiagNbhdSignCore`.
-/

noncomputable section

open Filter Topology Pointwise Set

namespace GSpinGGP

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section Defs

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) (x : ↥(GSpin d.QW))

/-- **Stability under `Z̃_G(diag x)` acting by twisted conjugation**: for `w ∈ Z̃_G(diag x)` with
`w (diag x) w⁻¹ = a · diag x`, the map `y ↦ a⁻¹ w y w⁻¹` (which fixes `diag x` and is
conjugation by `w` followed by the central translation by `a⁻¹`) maps `S` into `S`.  Auxiliary:
in Beuzart-Plessis, Astérisque 418, p. 250, `Z_G(x) = G_x` and no twist occurs. -/
def IsDiagSignStable (S : Set ↥d.G) : Prop :=
  ∀ w ∈ d.centralizerModAG (d.diag x), ∀ a : ↥d.G, w * d.diag x * w⁻¹ = a * d.diag x →
    ∀ y ∈ S, a⁻¹ * (w * y * w⁻¹) ∈ S

variable {d x} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- **Factorwise stability under `Z̃_G(diag x)`** of `Ω' ⊆ G'_x(F)` and `Ω'' ⊆ T_x(F)`:
* `w ι(Ω') w⁻¹ ⊆ ι(Ω')` for `w ∈ Z̃_G(diag x)` (`ι = fixEmbed`);
* `ε · v incl(Ω'') v⁻¹ ⊆ incl(Ω'')` for `v ∈ GSpin(V)(F)` and `ε ∈ F^×` with
  `v incl(x) v⁻¹ = ε incl(x)`.
Auxiliary (the `GSpin` form of the `Z_G(x)(F)`-invariance in Beuzart-Plessis, Astérisque 418,
p. 250). -/
structure IsDiagSignDomain (Ω' : Set ↥(d.restrictFix x hx).G) (Ω'' : Set ↥(d.torusOf x)) :
    Prop where
  left : ∀ w ∈ d.centralizerModAG (d.diag x), ∀ g' ∈ Ω',
    w * d.fixEmbed hx g' * w⁻¹ ∈ d.fixEmbed hx '' Ω'
  right : ∀ (v : ↥(GSpin d.QV)) (ε : Fˣ), v * d.incl x * v⁻¹ = scalarGSpin d.QV ε * d.incl x →
    ∀ t ∈ Ω'', scalarGSpin d.QV ε * (v * d.incl t * v⁻¹) ∈
      (fun u : ↥(d.torusOf x) => d.incl (u : ↥(GSpin d.QW))) '' Ω''

end Defs

section Transport

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)}

/-- The `W`- and `V`-components of `w (diag x) w⁻¹ = (ε₁, ε₂) diag x`. -/
theorem conj_eq_of_conj_diag {w : ↥d.G} {ε₁ ε₂ : Fˣ}
    (h : w * d.diag x * w⁻¹ = d.scalarPair ε₁ ε₂ * d.diag x) :
    d.fst w * x * (d.fst w)⁻¹ = scalarGSpin d.QW ε₁ * x ∧
      d.snd w * d.incl x * (d.snd w)⁻¹ = scalarGSpin d.QV ε₂ * d.incl x := by
  have h1 := congrArg d.fst h
  have h2 := congrArg d.snd h
  simp only [map_mul, map_inv] at h1 h2
  exact ⟨h1, h2⟩

/-- `ε · v incl(t) v⁻¹ ∈ incl(T_x)` for `t ∈ T_x`, `v incl(x) v⁻¹ = c incl(x)`. -/
theorem exists_incl_eq_scalar_mul_conj {v : ↥(GSpin d.QV)} {c ε : Fˣ}
    (h : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) (t : ↥(d.torusOf x)) :
    ∃ u : ↥(d.torusOf x), scalarGSpin d.QV ε * (v * d.incl t * v⁻¹) = d.incl u := by
  obtain ⟨u, hu, e⟩ := exists_incl_eq_conj h t.property
  refine ⟨d.txScalar x ε * ⟨u, hu⟩, ?_⟩
  rw [e, Subgroup.coe_mul, coe_txScalar, map_mul, incl_scalarGSpin]

/-- The sign of `v ∈ GSpin(V)(F)` with `v incl(x) v⁻¹ = c incl(x)` is `±1`. -/
theorem exists_sign_of_conj_incl {v : ↥(GSpin d.QV)} {c : Fˣ}
    (h : v * d.incl x * v⁻¹ = scalarGSpin d.QV c * d.incl x) :
    scalarGSpin d.QV c = scalarGSpin d.QV 1 ∨ scalarGSpin d.QV c = scalarGSpin d.QV (-1) := by
  obtain ⟨ε, hε, e⟩ := exists_sign_of_conj_eq_splitCentral_mul d.nondeg_QV
    (scalarGSpin_mem_splitCentralGSpin d.QV c) h
  have hc : scalarGSpin d.QV c = scalarGSpin d.QV ε := mul_right_cancel (h.symm.trans e)
  rcases hε with rfl | rfl
  · exact Or.inl hc
  · exact Or.inr hc

end Transport

section Shrink

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}

/-- **Shrinking the factors of a product good domain**: if `(Ω', Ω'')` is a product good domain
(`IsDiagProductDomain`) and `Ω'₂ ⊆ Ω'`, `Ω''₂ ⊆ Ω''` are invariant, open and closed, and contain
`1`, `x`, then `(Ω'₂, Ω''₂)` is a product good domain for the same neighbourhoods. -/
theorem IsDiagProductDomain.of_subset
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
    {Ω' Ω'₂ : Set ↥(d.restrictFix x hx).G} {Ω'' Ω''₂ : Set ↥(d.torusOf x)}
    (h : d.IsDiagProductDomain hx N N' N'' Ω' Ω'')
    (h1 : (1 : ↥(d.restrictFix x hx).G) ∈ Ω'₂) (hsub' : Ω'₂ ⊆ Ω') (ho' : IsOpen Ω'₂)
    (hc' : IsClosed Ω'₂) (hinv' : ∀ g z : ↥(d.restrictFix x hx).G, z ∈ Ω'₂ → g * z * g⁻¹ ∈ Ω'₂)
    (hxm : (⟨x, d.self_mem_torusOf x⟩ : ↥(d.torusOf x)) ∈ Ω''₂) (hsub'' : Ω''₂ ⊆ Ω'')
    (ho'' : IsOpen Ω''₂) (hc'' : IsClosed Ω''₂)
    (hinv'' : ∀ s t : ↥(d.torusOf x), t ∈ Ω''₂ → s * t * s⁻¹ ∈ Ω''₂) :
    d.IsDiagProductDomain hx N N' N'' Ω'₂ Ω''₂ := by
  classical
  set xT : ↥(d.torusOf x) := ⟨x, d.self_mem_torusOf x⟩ with hxT
  have hcent : ∀ q, d.centProd hx q * d.diag x = d.diag x * d.centProd hx q := fun q =>
    Subgroup.mem_centralizer_singleton_iff.mp (by rw [← d.range_centProd hx hss]; exact ⟨q, rfl⟩)
  have hsurj : ∀ g : ↥d.G, g * d.diag x = d.diag x * g → ∃ q, d.centProd hx q = g :=
    fun g hg => by
      have : g ∈ (d.centProd hx).range := by
        rw [d.range_centProd hx hss]; exact Subgroup.mem_centralizer_singleton_iff.mpr hg
      exact this
  have hcc : Continuous fun q => (⟨d.centProd hx q,
      Subgroup.mem_centralizer_singleton_iff.mpr (hcent q)⟩ : ↥(Subgroup.centralizer {d.diag x})) :=
    (d.continuous_centProd hx).subtype_mk _
  set P := Ω'₂ ×ˢ (Ω''₂ ×ˢ Ω''₂) with hPdef
  have hPsub : d.centProdSet hx Ω'₂ Ω''₂ ⊆ d.centProdSet hx Ω' Ω'' :=
    image_mono (prod_mono hsub' (prod_mono hsub'' hsub''))
  have himg : (Subtype.val ⁻¹' d.centProdSet hx Ω'₂ Ω''₂ :
      Set ↥(Subgroup.centralizer {d.diag x})) = d.centProdCent hx hss '' P := by
    ext z
    constructor
    · rintro ⟨p, hp, hpz⟩
      exact ⟨p, hp, Subtype.ext hpz⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
  have hopen : IsOpen (Subtype.val ⁻¹' d.centProdSet hx Ω'₂ Ω''₂ :
      Set ↥(Subgroup.centralizer {d.diag x})) := by
    rw [himg]; exact d.isOpenMap_centProdCent hx hss P (ho'.prod (ho''.prod ho''))
  have hclosed : IsClosed (Subtype.val ⁻¹' d.centProdSet hx Ω'₂ Ω''₂ :
      Set ↥(Subgroup.centralizer {d.diag x})) := by
    have hq := (d.isOpenMap_centProdCent hx hss).isQuotientMap hcc
      (d.surjective_centProdCent hx hss)
    rw [← hq.isClosed_preimage]
    exact isClosed_centProd_preimage_image hx (hc'.prod (hc''.prod hc'')) fun p hp =>
      ⟨h.txNormAbs_right _ (hsub'' hp.2.1), h.txNormAbs_right _ (hsub'' hp.2.2)⟩
  have hinvx : ∀ g : ↥d.G, g * d.diag x = d.diag x * g → ∀ y ∈ d.centProdSet hx Ω'₂ Ω''₂,
      g * y * g⁻¹ ∈ d.centProdSet hx Ω'₂ Ω''₂ := by
    intro g hg _ ⟨p, hp, hpy⟩
    obtain ⟨q, rfl⟩ := hsurj g hg
    exact ⟨q * p * q⁻¹, ⟨hinv' _ _ hp.1, hinv'' _ _ hp.2.1, hinv'' _ _ hp.2.2⟩,
      by rw [map_mul, map_mul, map_inv, hpy]⟩
  have hgood := h.isGoodDomain.mono hPsub hopen hclosed hinvx
  have hsatO : IsOpen (d.conjSat (d.centProdSet hx Ω'₂ Ω''₂)) :=
    isOpen_conjSat_of_descentJac_ne_zero hgood.commute hgood.isOpen hgood.descentJac_ne_zero
  have hsatC : IsClosed (d.conjSat (d.centProdSet hx Ω'₂ Ω''₂)) :=
    isClosed_conjSat_of_subset h.isGoodDomain h.isClosed_conjSat hPsub hgood.isClosed
      hgood.conj_mem
  obtain ⟨K', hK's, hK', hK'c⟩ : ∃ K ⊆ Ω'₂, IsCompact K ∧
      ∀ z ∈ Ω'₂, ∃ g : ↥(d.restrictFix x hx).G, ∃ k ∈ K, z = g * k * g⁻¹ := by
    obtain ⟨K, -, hK, hKc⟩ := h.exists_isCompact_left
    refine ⟨K ∩ Ω'₂, inter_subset_right, hK.inter_right hc', fun z hz => ?_⟩
    obtain ⟨g, k, hk, rfl⟩ := hKc _ (hsub' hz)
    refine ⟨g, k, ⟨hk, ?_⟩, rfl⟩
    have := hinv' g⁻¹ _ hz
    rwa [show g⁻¹ * (g * k * g⁻¹) * g⁻¹⁻¹ = k by group] at this
  obtain ⟨K'', hK''s, hK'', hK''c⟩ : ∃ K ⊆ Ω''₂, IsCompact K ∧
      ∀ t ∈ Ω''₂, ∃ s : ↥(d.torusOf x), ∃ k ∈ K, t = s * k * s⁻¹ := by
    obtain ⟨K, -, hK, hKc⟩ := h.exists_isCompact_right
    refine ⟨K ∩ Ω''₂, inter_subset_right, hK.inter_right hc'', fun t ht => ?_⟩
    obtain ⟨s, k, hk, rfl⟩ := hKc _ (hsub'' ht)
    refine ⟨s, k, ⟨hk, ?_⟩, rfl⟩
    have := hinv'' s⁻¹ _ ht
    rwa [show s⁻¹ * (s * k * s⁻¹) * s⁻¹⁻¹ = k by group] at this
  refine ⟨h1, ho', hc', hinv', ⟨K', hK's, hK', hK'c⟩, fun z hz => h.small_left z (hsub' hz),
    hxm, ho'', hc'', hinv'', ⟨K'', hK''s, hK'', hK''c⟩, fun t ht => h.small_right t (hsub'' ht),
    fun t ht => h.txNormAbs_right t (hsub'' ht), hgood,
    ⟨(1, (xT, xT)), ⟨h1, hxm, hxm⟩, d.centProd_one_torus hx xT⟩,
    fun y hy => h.small y (hPsub hy),
    fun g a ha y hy z hz e => h.mem_centralizerModAG g a ha y (hPsub hy) z (hPsub hz) e,
    hsatO, hsatC, ?_⟩
  refine d.isInvariantClopen_AG_mul hsatO hsatC (fun g y hy => conj_mem_conjSat hy g)
    ((hK'.prod (hK''.prod hK'')).image (d.continuous_centProd hx)) fun g hg => ?_
  obtain ⟨h₀, _, ⟨p, hp, rfl⟩, rfl⟩ := hg
  obtain ⟨g', k', hk', e'⟩ := hK'c _ hp.1
  obtain ⟨s₁, k₁, hk₁, e₁⟩ := hK''c _ hp.2.1
  obtain ⟨s₂, k₂, hk₂, e₂⟩ := hK''c _ hp.2.2
  refine ⟨h₀ * d.centProd hx (g', (s₁, s₂)), d.centProd hx (k', (k₁, k₂)),
    ⟨_, ⟨hk', hk₁, hk₂⟩, rfl⟩, ?_⟩
  have ep : p = (g', (s₁, s₂)) * (k', (k₁, k₂)) * (g', (s₁, s₂))⁻¹ :=
    Prod.ext e' (Prod.ext e₁ e₂)
  rw [ep, map_mul, map_mul, map_inv]
  group

end Shrink

section Compact

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}
variable {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
variable {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}

/-- **`Ω_x` is relatively compact modulo `G_x(F)`-conjugation** (Beuzart-Plessis, Astérisque
418, proof of Prop 11.6.1, p. 250): there is a compact `K ⊆ Ω_x` such that every point of `Ω_x`
is conjugate into `K` by an element of the centralizer of `diag x`; `K` is the image of the
compact sets of the factors. -/
theorem IsDiagProductDomain.exists_isCompact
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (h : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') :
    ∃ K ⊆ d.centProdSet hx Ω' Ω'', IsCompact K ∧ ∀ y ∈ d.centProdSet hx Ω' Ω'',
      ∃ g : ↥d.G, g * d.diag x = d.diag x * g ∧ ∃ k ∈ K, y = g * k * g⁻¹ := by
  obtain ⟨K', hK's, hK', hK'c⟩ := h.exists_isCompact_left
  obtain ⟨K'', hK''s, hK'', hK''c⟩ := h.exists_isCompact_right
  refine ⟨d.centProd hx '' (K' ×ˢ (K'' ×ˢ K'')),
    image_mono (prod_mono hK's (prod_mono hK''s hK''s)),
    (hK'.prod (hK''.prod hK'')).image (d.continuous_centProd hx), ?_⟩
  rintro _ ⟨⟨g', t₁, t₂⟩, ⟨hg', ht₁, ht₂⟩, rfl⟩
  obtain ⟨a, k', hk', e'⟩ := hK'c g' hg'
  obtain ⟨s₁, k₁, hk₁, e₁⟩ := hK''c t₁ ht₁
  obtain ⟨s₂, k₂, hk₂, e₂⟩ := hK''c t₂ ht₂
  refine ⟨d.centProd hx (a, (s₁, s₂)), Subgroup.mem_centralizer_singleton_iff.mp
      (by rw [← d.range_centProd hx hss]; exact ⟨_, rfl⟩),
    d.centProd hx (k', (k₁, k₂)), ⟨_, ⟨hk', hk₁, hk₂⟩, rfl⟩, ?_⟩
  have ep : ((g', (t₁, t₂)) : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x))) =
      (a, (s₁, s₂)) * (k', (k₁, k₂)) * (a, (s₁, s₂))⁻¹ := Prod.ext e' (Prod.ext e₁ e₂)
  rw [ep, map_mul, map_mul, map_inv]

/-- The invariant `H_{G'_x}` takes finitely many values on `Ω'` (it is conjugation invariant
and locally constant, and `Ω'` is compact modulo conjugation). -/
theorem IsDiagProductDomain.finite_image_hcG_left
    (h : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') : ((d.restrictFix x hx).hcG '' Ω').Finite := by
  obtain ⟨K', -, hK', hK'c⟩ := h.exists_isCompact_left
  refine ((d.restrictFix x hx).finite_image_hcG hK').subset ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨g, k, hk, rfl⟩ := hK'c z hz
  exact ⟨k, hk, by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]⟩

/-- The invariant `H_G` takes finitely many values on `Ω_x`. -/
theorem IsDiagProductDomain.finite_image_hcG
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (h : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') :
    (d.hcG '' d.centProdSet hx Ω' Ω'').Finite := by
  obtain ⟨K, -, hK, hKc⟩ := h.exists_isCompact hss
  refine (d.finite_image_hcG hK).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨g, -, k, hk, rfl⟩ := hKc y hy
  exact ⟨k, hk, by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]⟩

end Compact

section Stable

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}

/-- The inverse of a sign pair is itself. -/
theorem scalarPair_inv_of_sign {ε₁ ε₂ : Fˣ} (h₁ : ε₁ = 1 ∨ ε₁ = -1) (h₂ : ε₂ = 1 ∨ ε₂ = -1) :
    (d.scalarPair ε₁ ε₂)⁻¹ = d.scalarPair ε₁ ε₂ := by
  have hi : ∀ ε : Fˣ, (ε = 1 ∨ ε = -1) → ε⁻¹ = ε := by
    rintro _ (rfl | rfl) <;> simp
  refine d.G_ext ?_ ?_
  · rw [map_inv]
    change (scalarGSpin d.QW ε₁)⁻¹ = scalarGSpin d.QW ε₁
    rw [← map_inv, hi ε₁ h₁]
  · rw [map_inv]
    change (scalarGSpin d.QV ε₂)⁻¹ = scalarGSpin d.QV ε₂
    rw [← map_inv, hi ε₂ h₂]

/-- **Factorwise stability gives stability of the product** under `Z̃_G(diag x)`: for
`w = (w₁, w₂) ∈ Z̃_G(diag x)` with sign `(ε₁, ε₂)`, `(ε₁, ε₂) w · ι(g') (t₁, incl t₂) · w⁻¹ =
ι(h') (u₁, incl u₂)` with `w ι(g') w⁻¹ = ι(h')`, `incl(u₁) = ε₁ incl(w₁ t₁ w₁⁻¹)` (the map of
`v = incl w₁`) and `incl(u₂) = ε₂ w₂ incl(t₂) w₂⁻¹`. -/
theorem IsDiagSignDomain.isDiagSignStable {Ω' : Set ↥(d.restrictFix x hx).G}
    {Ω'' : Set ↥(d.torusOf x)} (h : d.IsDiagSignDomain hx Ω' Ω'') :
    d.IsDiagSignStable x (d.centProdSet hx Ω' Ω'') := by
  rintro w hw a ha _ ⟨⟨g', t₁, t₂⟩, ⟨hg', ht₁, ht₂⟩, rfl⟩
  obtain ⟨ε₁, ε₂, h₁, h₂, hε⟩ := d.exists_sign_of_mem_centralizerModAG_diag hw
  have hae : a = d.scalarPair ε₁ ε₂ := mul_right_cancel (ha.symm.trans hε)
  obtain ⟨hw₁, hw₂⟩ := conj_eq_of_conj_diag hε
  obtain ⟨h', hh', eh⟩ := h.left w hw g' hg'
  have hv₁ : d.incl (d.fst w) * d.incl x * (d.incl (d.fst w))⁻¹ =
      scalarGSpin d.QV ε₁ * d.incl x := by
    rw [← map_inv, ← map_mul, ← map_mul, hw₁, map_mul, incl_scalarGSpin]
  obtain ⟨u₁, hu₁, eu₁⟩ := h.right _ ε₁ hv₁ t₁ ht₁
  obtain ⟨u₂, hu₂, eu₂⟩ := h.right _ ε₂ hw₂ t₂ ht₂
  have hu₁' : (u₁ : ↥(GSpin d.QW)) = scalarGSpin d.QW ε₁ * (d.fst w * t₁ * (d.fst w)⁻¹) := by
    apply d.incl_injective
    have eu₁' : d.incl (u₁ : ↥(GSpin d.QW)) = _ := eu₁
    rw [eu₁', map_mul, incl_scalarGSpin, map_mul, map_mul, map_inv]
  refine ⟨(h', (u₁, u₂)), ⟨hh', hu₁, hu₂⟩, ?_⟩
  have hc : a⁻¹ * w * d.fixEmbed hx g' * w⁻¹ = d.fixEmbed hx h' * a⁻¹ := by
    rw [mul_assoc a⁻¹, mul_assoc a⁻¹, ← eh]
    exact (Subgroup.mem_center_iff.mp (d.AG_le_center (d.AG.inv_mem
      (hae ▸ d.scalarPair_mem_AG ε₁ ε₂))) _).symm
  rw [centProd_apply, centProd_apply]
  calc d.fixEmbed hx h' * d.pair ((u₁ : ↥(GSpin d.QW)), d.incl (u₂ : ↥(GSpin d.QW))) =
      d.fixEmbed hx h' * (a⁻¹ * (w * d.pair ((t₁ : ↥(GSpin d.QW)),
        d.incl (t₂ : ↥(GSpin d.QW))) * w⁻¹)) := by
        congr 1
        rw [hae, scalarPair_inv_of_sign h₁ h₂]
        refine d.G_ext ?_ ?_
        · simp only [map_mul, map_inv, fst_pair]
          rw [hu₁']
          rfl
        · simp only [map_mul, map_inv, snd_pair]
          exact eu₂
    _ = (a⁻¹ * w * d.fixEmbed hx g' * w⁻¹) * (w * d.pair ((t₁ : ↥(GSpin d.QW)),
        d.incl (t₂ : ↥(GSpin d.QW))) * w⁻¹) := by
        rw [hc]; group
    _ = _ := by group

end Stable

end GGPData

end GSpinGGP
