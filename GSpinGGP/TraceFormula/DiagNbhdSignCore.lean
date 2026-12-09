/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DiagNbhdSign
import GSpinGGP.Foundations.ClopenFamily

/-!
# Existence of product good domains at `diag x` stable under `Z̃_G(diag x)`

* `signCoreLeft hx Ω'`, `signCoreRight x Ω''`: the largest subsets of the factors that are
  stable in the sense of `IsDiagSignDomain` (`isDiagSignDomain_signCore`).  Each is an
  intersection over `Z̃_G(diag x)` (resp. over the pairs `(v, ε)`); the intersected sets depend
  only on the sign (`preimage_conj_fixEmbed_eq`, `preimage_conj_incl_eq`: two elements with the
  same sign differ by the centralizer, which acts on the factors by conjugation), so the
  intersections are finite and the cores are open and closed.
* `IsDiagProductDomain.signCore`: the sign cores of a product good domain form one;
  `scalarPair_mul_mem_signCoreLeft`, `txScalar_mul_mem_signCoreRight`: they keep stability under
  central scalars.
* `exists_isDiagProductDomain_isDiagSignDomain`: inside any neighbourhoods there is a product
  good domain (`IsDiagProductDomain`) whose factors are stable (`IsDiagSignDomain`).
-/

noncomputable section

open Filter Topology Pointwise Set

namespace GSpinGGP

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section Core

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- `fixEmbed : G'_x(F) → G(F)` is a closed embedding. -/
theorem isClosedEmbedding_fixEmbed : IsClosedEmbedding (d.fixEmbed hx) := by
  have e : ⇑(d.fixEmbed hx) = d.pairEquiv ∘ Prod.map
      (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg)
      (GSpin.map (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV) ∘
      (d.restrictFix x hx).pairEquiv.symm := rfl
  rw [e]
  exact d.pairEquiv.toHomeomorph.isClosedEmbedding.comp
    (((GSpin.isClosedEmbedding_map _ _).prodMap (GSpin.isClosedEmbedding_map _ _)).comp
      (d.restrictFix x hx).pairEquiv.symm.toHomeomorph.isClosedEmbedding)

variable (d x) in
/-- `T_x(F) → GSpin(V)(F)`, `t ↦ incl t`, is a closed embedding. -/
theorem isClosedEmbedding_incl_torusOf :
    IsClosedEmbedding (fun u : ↥(d.torusOf x) => d.incl (u : ↥(GSpin d.QW))) :=
  (GSpin.isClosedEmbedding_map _ _).comp (d.isClosed_torusOf x).isClosedEmbedding_subtypeVal

variable (d) in
/-- The largest subset of `Ω' ⊆ G'_x(F)` mapped into `ι(Ω')` by conjugation by every
`w ∈ Z̃_G(diag x)` (`ι = fixEmbed`).  Auxiliary. -/
def signCoreLeft (Ω' : Set ↥(d.restrictFix x hx).G) : Set ↥(d.restrictFix x hx).G :=
  {g' | ∀ w ∈ d.centralizerModAG (d.diag x), w * d.fixEmbed hx g' * w⁻¹ ∈ d.fixEmbed hx '' Ω'}

variable (d x) in
/-- The largest subset of `Ω'' ⊆ T_x(F)` mapped into `incl(Ω'')` by `t ↦ ε v incl(t) v⁻¹` for
every `v ∈ GSpin(V)(F)`, `ε ∈ F^×` with `v incl(x) v⁻¹ = ε incl(x)`.  Auxiliary. -/
def signCoreRight (Ω'' : Set ↥(d.torusOf x)) : Set ↥(d.torusOf x) :=
  {t | ∀ (v : ↥(GSpin d.QV)) (ε : Fˣ), v * d.incl x * v⁻¹ = scalarGSpin d.QV ε * d.incl x →
    scalarGSpin d.QV ε * (v * d.incl (t : ↥(GSpin d.QW)) * v⁻¹) ∈
      (fun u : ↥(d.torusOf x) => d.incl (u : ↥(GSpin d.QW))) '' Ω''}

/-- The sign cores are stable (`IsDiagSignDomain`). -/
theorem isDiagSignDomain_signCore (Ω' : Set ↥(d.restrictFix x hx).G)
    (Ω'' : Set ↥(d.torusOf x)) :
    d.IsDiagSignDomain hx (d.signCoreLeft hx Ω') (d.signCoreRight x Ω'') := by
  refine ⟨fun w hw g' hg' => ?_, fun v ε hv t ht => ?_⟩
  · obtain ⟨ε₁, ε₂, -, -, hε⟩ := d.exists_sign_of_mem_centralizerModAG_diag hw
    obtain ⟨h', eh⟩ := exists_fixEmbed_eq_conj hx hε g'
    refine ⟨h', fun w' hw' => ?_, eh.symm⟩
    have := hg' (w' * w) ((d.centralizerModAG (d.diag x)).mul_mem hw' hw)
    rw [← eh]
    rwa [show (w' * w) * d.fixEmbed hx g' * (w' * w)⁻¹ =
      w' * (w * d.fixEmbed hx g' * w⁻¹) * w'⁻¹ by group] at this
  · obtain ⟨u, eu⟩ := exists_incl_eq_scalar_mul_conj (ε := ε) hv t
    refine ⟨u, fun v' ε' hv' => ?_, eu.symm⟩
    have hz : ∀ (c : Fˣ) (y : ↥(GSpin d.QV)), y * scalarGSpin d.QV c = scalarGSpin d.QV c * y :=
      fun c y => Subgroup.mem_center_iff.mp (scalarGSpin_mem_center d.QV c) y
    have hvv : (v' * v) * d.incl x * (v' * v)⁻¹ = scalarGSpin d.QV (ε' * ε) * d.incl x := by
      calc (v' * v) * d.incl x * (v' * v)⁻¹ = v' * (v * d.incl x * v⁻¹) * v'⁻¹ := by group
        _ = v' * scalarGSpin d.QV ε * d.incl x * v'⁻¹ := by rw [hv]; group
        _ = scalarGSpin d.QV ε * (v' * d.incl x * v'⁻¹) := by rw [hz]; group
        _ = scalarGSpin d.QV (ε' * ε) * d.incl x := by
          rw [hv', map_mul, ← mul_assoc, ← hz]
    have e : scalarGSpin d.QV ε' * (v' * d.incl (u : ↥(GSpin d.QW)) * v'⁻¹) =
        scalarGSpin d.QV (ε' * ε) * ((v' * v) * d.incl (t : ↥(GSpin d.QW)) * (v' * v)⁻¹) := by
      rw [← eu, map_mul, ← mul_assoc v' (scalarGSpin d.QV ε), hz ε v']
      group
    rw [e]
    exact ht _ _ hvv

/-- Conjugation by `w ∈ Z̃_G(diag x)` followed by `ι⁻¹`: the set of `g'` with
`w ι(g') w⁻¹ ∈ ι(Ω')` is `G'_x(F)`-invariant when `Ω'` is. -/
theorem conj_mem_preimage_conj_fixEmbed {Ω' : Set ↥(d.restrictFix x hx).G}
    (hinv : ∀ g z : ↥(d.restrictFix x hx).G, z ∈ Ω' → g * z * g⁻¹ ∈ Ω')
    {w : ↥d.G} (hw : w ∈ d.centralizerModAG (d.diag x)) {g' : ↥(d.restrictFix x hx).G}
    (hg' : w * d.fixEmbed hx g' * w⁻¹ ∈ d.fixEmbed hx '' Ω') (h : ↥(d.restrictFix x hx).G) :
    w * d.fixEmbed hx (h * g' * h⁻¹) * w⁻¹ ∈ d.fixEmbed hx '' Ω' := by
  obtain ⟨ε₁, ε₂, -, -, hε⟩ := d.exists_sign_of_mem_centralizerModAG_diag hw
  obtain ⟨h'', eh⟩ := exists_fixEmbed_eq_conj hx hε h
  obtain ⟨g'', hg'', e⟩ := hg'
  refine ⟨h'' * g'' * h''⁻¹, hinv _ _ hg'', ?_⟩
  simp only [map_mul, map_inv]
  rw [e, ← eh]
  group

/-- Two elements of `Z̃_G(diag x)` with the same sign differ by an element of `G_x`, so their
conjugations differ on `ι(G'_x)` by a conjugation of `G'_x`. -/
theorem exists_conj_fixEmbed_eq
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) {w w' : ↥d.G}
    (e : w * d.diag x * w⁻¹ = w' * d.diag x * w'⁻¹) :
    ∃ h : ↥(d.restrictFix x hx).G, ∀ g', w * d.fixEmbed hx g' * w⁻¹ =
      w' * d.fixEmbed hx (h * g' * h⁻¹) * w'⁻¹ := by
  have hq : (w'⁻¹ * w) * d.diag x = d.diag x * (w'⁻¹ * w) := by
    calc (w'⁻¹ * w) * d.diag x = w'⁻¹ * (w * d.diag x * w⁻¹) * w := by group
      _ = w'⁻¹ * (w' * d.diag x * w'⁻¹) * w := by rw [e]
      _ = _ := by group
  have hmem : w'⁻¹ * w ∈ (d.centProd hx).range := by
    rw [d.range_centProd hx hss]; exact Subgroup.mem_centralizer_singleton_iff.mpr hq
  obtain ⟨⟨g₀, t₁, t₂⟩, hp⟩ := hmem
  refine ⟨g₀, fun g' => ?_⟩
  have hc := d.commute_fixEmbed_pair_incl hx g' t₁.property t₂.property
  have hw : w = w' * d.centProd hx (g₀, (t₁, t₂)) := by rw [hp]; group
  have key : d.centProd hx (g₀, (t₁, t₂)) * d.fixEmbed hx g' * (d.centProd hx (g₀, (t₁, t₂)))⁻¹ =
      d.fixEmbed hx (g₀ * g' * g₀⁻¹) := by
    rw [centProd_apply, map_mul, map_mul, map_inv, mul_assoc (d.fixEmbed hx g₀), ← hc.eq]
    group
  rw [← key, hw]
  group

/-- The sets `{g' : w ι(g') w⁻¹ ∈ ι(Ω')}`, `w ∈ Z̃_G(diag x)`, depend only on the sign of `w`. -/
theorem preimage_conj_fixEmbed_eq
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {Ω' : Set ↥(d.restrictFix x hx).G}
    (hinv : ∀ g z : ↥(d.restrictFix x hx).G, z ∈ Ω' → g * z * g⁻¹ ∈ Ω')
    {w w' : ↥d.G} (hw' : w' ∈ d.centralizerModAG (d.diag x))
    (e : w * d.diag x * w⁻¹ = w' * d.diag x * w'⁻¹) :
    (fun g' => w * d.fixEmbed hx g' * w⁻¹) ⁻¹' (d.fixEmbed hx '' Ω') =
      (fun g' => w' * d.fixEmbed hx g' * w'⁻¹) ⁻¹' (d.fixEmbed hx '' Ω') := by
  obtain ⟨h, eh⟩ := exists_conj_fixEmbed_eq hx hss e
  ext g'
  simp only [mem_preimage, eh]
  constructor
  · intro hg
    have := conj_mem_preimage_conj_fixEmbed hx hinv hw' hg h⁻¹
    rwa [show h⁻¹ * (h * g' * h⁻¹) * h⁻¹⁻¹ = g' by group] at this
  · exact fun hg => conj_mem_preimage_conj_fixEmbed hx hinv hw' hg h

variable (d x) in
/-- `t ↦ ε v incl(t) v⁻¹` followed by `incl⁻¹`: the set of `t` with `ε v incl(t) v⁻¹ ∈ incl(Ω'')`
is `T_x(F)`-invariant when `Ω''` is. -/
theorem conj_mem_preimage_conj_incl {Ω'' : Set ↥(d.torusOf x)}
    (hinv : ∀ s t : ↥(d.torusOf x), t ∈ Ω'' → s * t * s⁻¹ ∈ Ω'')
    {v : ↥(GSpin d.QV)} {ε : Fˣ} (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV ε * d.incl x)
    {t : ↥(d.torusOf x)}
    (ht : scalarGSpin d.QV ε * (v * d.incl (t : ↥(GSpin d.QW)) * v⁻¹) ∈
      (fun u : ↥(d.torusOf x) => d.incl (u : ↥(GSpin d.QW))) '' Ω'') (s : ↥(d.torusOf x)) :
    scalarGSpin d.QV ε * (v * d.incl ((s * t * s⁻¹ : ↥(d.torusOf x)) : ↥(GSpin d.QW)) * v⁻¹) ∈
      (fun u : ↥(d.torusOf x) => d.incl (u : ↥(GSpin d.QW))) '' Ω'' := by
  obtain ⟨u, hu, eu⟩ := exists_incl_eq_conj hv s.property
  obtain ⟨t'', ht'', e⟩ := ht
  have e' : d.incl (t'' : ↥(GSpin d.QW)) = _ := e
  refine ⟨⟨u, hu⟩ * t'' * ⟨u, hu⟩⁻¹, hinv _ _ ht'', ?_⟩
  have hz := Subgroup.mem_center_iff.mp (scalarGSpin_mem_center d.QV ε)
  change d.incl (u * (t'' : ↥(GSpin d.QW)) * u⁻¹) = _
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
  rw [e', ← eu, ← mul_assoc (v * d.incl (s : ↥(GSpin d.QW)) * v⁻¹), hz]
  group

variable (d x) in
/-- Two `v, v' ∈ GSpin(V)(F)` with the same sign on `incl(x)` differ by the centralizer of
`incl(x)`, which acts on `incl(T_x)` through `T_x`. -/
theorem exists_conj_incl_eq
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)) {v v' : ↥(GSpin d.QV)}
    (e : v * d.incl x * v⁻¹ = v' * d.incl x * v'⁻¹) :
    ∃ s : ↥(d.torusOf x), ∀ t : ↥(d.torusOf x), v * d.incl (t : ↥(GSpin d.QW)) * v⁻¹ =
      v' * d.incl ((s * t * s⁻¹ : ↥(d.torusOf x)) : ↥(GSpin d.QW)) * v'⁻¹ := by
  have hq : (v'⁻¹ * v) * d.incl x = d.incl x * (v'⁻¹ * v) := by
    calc (v'⁻¹ * v) * d.incl x = v'⁻¹ * (v * d.incl x * v⁻¹) * v := by group
      _ = v'⁻¹ * (v' * d.incl x * v'⁻¹) * v := by rw [e]
      _ = _ := by group
  have hcomm : d.pair (1, v'⁻¹ * v) * d.diag x = d.diag x * d.pair (1, v'⁻¹ * v) := by
    refine d.G_ext ?_ ?_
    · simp only [map_mul, fst_pair, one_mul, mul_one]
    · simp only [map_mul, snd_pair]
      exact hq
  have hmem : d.pair (1, v'⁻¹ * v) ∈ (d.centProd hx).range := by
    rw [d.range_centProd hx hss]; exact Subgroup.mem_centralizer_singleton_iff.mpr hcomm
  obtain ⟨⟨g₀, t₁, t₂⟩, hp⟩ := hmem
  have hs := congrArg d.snd hp
  rw [centProd_apply, map_mul, snd_fixEmbed, snd_pair, snd_pair] at hs
  refine ⟨t₂, fun t => ?_⟩
  have hm := d.commute_incl_fixMapV_of_mem_torusOf hx (t₂ * t * t₂⁻¹).property
    ((d.restrictFix x hx).snd g₀)
  set M := GSpin.map (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV ((d.restrictFix x hx).snd g₀)
  have hs' : M * d.incl (t₂ : ↥(GSpin d.QW)) = v'⁻¹ * v := hs
  have hX : d.incl (t₂ : ↥(GSpin d.QW)) * d.incl (t : ↥(GSpin d.QW)) *
      (d.incl (t₂ : ↥(GSpin d.QW)))⁻¹ =
      d.incl ((t₂ * t * t₂⁻¹ : ↥(d.torusOf x)) : ↥(GSpin d.QW)) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
  have key : (v'⁻¹ * v) * d.incl (t : ↥(GSpin d.QW)) * (v'⁻¹ * v)⁻¹ =
      d.incl ((t₂ * t * t₂⁻¹ : ↥(d.torusOf x)) : ↥(GSpin d.QW)) := by
    rw [← hs']
    calc (M * d.incl (t₂ : ↥(GSpin d.QW))) * d.incl (t : ↥(GSpin d.QW)) *
          (M * d.incl (t₂ : ↥(GSpin d.QW)))⁻¹ =
        M * (d.incl (t₂ : ↥(GSpin d.QW)) * d.incl (t : ↥(GSpin d.QW)) *
          (d.incl (t₂ : ↥(GSpin d.QW)))⁻¹) * M⁻¹ := by group
      _ = M * d.incl ((t₂ * t * t₂⁻¹ : ↥(d.torusOf x)) : ↥(GSpin d.QW)) * M⁻¹ := by rw [hX]
      _ = _ := by rw [← hm.eq]; group
  rw [← key]
  group

variable (d x) in
/-- The sets `{t : ε v incl(t) v⁻¹ ∈ incl(Ω'')}` depend only on `ε`. -/
theorem preimage_conj_incl_eq
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)) {Ω'' : Set ↥(d.torusOf x)}
    (hinv : ∀ s t : ↥(d.torusOf x), t ∈ Ω'' → s * t * s⁻¹ ∈ Ω'')
    {v v' : ↥(GSpin d.QV)} {ε ε' : Fˣ}
    (hv : v * d.incl x * v⁻¹ = scalarGSpin d.QV ε * d.incl x)
    (hv' : v' * d.incl x * v'⁻¹ = scalarGSpin d.QV ε' * d.incl x)
    (e : scalarGSpin d.QV ε = scalarGSpin d.QV ε') :
    (fun t : ↥(d.torusOf x) => scalarGSpin d.QV ε * (v * d.incl (t : ↥(GSpin d.QW)) * v⁻¹)) ⁻¹'
        ((fun u : ↥(d.torusOf x) => d.incl (u : ↥(GSpin d.QW))) '' Ω'') =
      (fun t : ↥(d.torusOf x) => scalarGSpin d.QV ε' * (v' * d.incl (t : ↥(GSpin d.QW)) * v'⁻¹))
        ⁻¹' ((fun u : ↥(d.torusOf x) => d.incl (u : ↥(GSpin d.QW))) '' Ω'') := by
  obtain ⟨s, hs⟩ := exists_conj_incl_eq d x hss hx (hv.trans (e ▸ hv'.symm))
  ext t
  simp only [mem_preimage, hs, e]
  constructor
  · intro ht
    have := conj_mem_preimage_conj_incl d x hinv hv' ht s⁻¹
    rwa [show s⁻¹ * (s * t * s⁻¹) * s⁻¹⁻¹ = t by group] at this
  · exact fun ht => conj_mem_preimage_conj_incl d x hinv hv' ht s

/-- `signCoreLeft Ω'` is the intersection over `w ∈ Z̃_G(diag x)` of the preimages. -/
theorem signCoreLeft_eq_iInter (Ω' : Set ↥(d.restrictFix x hx).G) :
    d.signCoreLeft hx Ω' = ⋂ w : ↥(d.centralizerModAG (d.diag x)),
      (fun g' => (w : ↥d.G) * d.fixEmbed hx g' * (w : ↥d.G)⁻¹) ⁻¹' (d.fixEmbed hx '' Ω') := by
  ext g'
  simp only [signCoreLeft, mem_ofPred_eq, mem_iInter, mem_preimage, Subtype.forall]

/-- `signCoreRight Ω''` is the intersection over the pairs `(v, ε)` of the preimages. -/
theorem signCoreRight_eq_iInter (Ω'' : Set ↥(d.torusOf x)) :
    d.signCoreRight x Ω'' = ⋂ p : {p : ↥(GSpin d.QV) × Fˣ //
        p.1 * d.incl x * p.1⁻¹ = scalarGSpin d.QV p.2 * d.incl x},
      (fun t : ↥(d.torusOf x) =>
        scalarGSpin d.QV p.val.2 * (p.val.1 * d.incl (t : ↥(GSpin d.QW)) * p.val.1⁻¹)) ⁻¹'
        ((fun u : ↥(d.torusOf x) => d.incl (u : ↥(GSpin d.QW))) '' Ω'') := by
  ext t
  simp only [signCoreRight, mem_ofPred_eq, mem_iInter, mem_preimage, Subtype.forall,
    Prod.forall]

/-- `signCoreLeft Ω' ⊆ Ω'` (take `w = 1`). -/
theorem signCoreLeft_subset (Ω' : Set ↥(d.restrictFix x hx).G) : d.signCoreLeft hx Ω' ⊆ Ω' := by
  intro g' hg'
  obtain ⟨g'', hg'', e⟩ := hg' 1 (Subgroup.one_mem _)
  rw [one_mul, inv_one, mul_one] at e
  exact (isClosedEmbedding_fixEmbed hx).injective e ▸ hg''

/-- `signCoreRight Ω'' ⊆ Ω''` (take `v = 1`, `ε = 1`). -/
theorem signCoreRight_subset (Ω'' : Set ↥(d.torusOf x)) : d.signCoreRight x Ω'' ⊆ Ω'' := by
  intro t ht
  obtain ⟨u, hu, e⟩ := ht 1 1 (by rw [map_one, one_mul, inv_one, mul_one])
  rw [map_one, one_mul, one_mul, inv_one, mul_one] at e
  exact (isClosedEmbedding_incl_torusOf d x).injective e ▸ hu

/-- `1 ∈ signCoreLeft Ω'` when `1 ∈ Ω'`. -/
theorem one_mem_signCoreLeft {Ω' : Set ↥(d.restrictFix x hx).G}
    (h1 : (1 : ↥(d.restrictFix x hx).G) ∈ Ω') : 1 ∈ d.signCoreLeft hx Ω' :=
  fun w _ => ⟨1, h1, by rw [map_one, mul_one, mul_inv_cancel]⟩

/-- `signCoreLeft Ω'` is `G'_x(F)`-invariant when `Ω'` is. -/
theorem conj_mem_signCoreLeft {Ω' : Set ↥(d.restrictFix x hx).G}
    (hinv : ∀ g z : ↥(d.restrictFix x hx).G, z ∈ Ω' → g * z * g⁻¹ ∈ Ω')
    (g z : ↥(d.restrictFix x hx).G) (hz : z ∈ d.signCoreLeft hx Ω') :
    g * z * g⁻¹ ∈ d.signCoreLeft hx Ω' :=
  fun w hw => conj_mem_preimage_conj_fixEmbed hx hinv hw (hz w hw) g

/-- `signCoreRight Ω''` is `T_x(F)`-invariant when `Ω''` is. -/
theorem conj_mem_signCoreRight {Ω'' : Set ↥(d.torusOf x)}
    (hinv : ∀ s t : ↥(d.torusOf x), t ∈ Ω'' → s * t * s⁻¹ ∈ Ω'')
    (s t : ↥(d.torusOf x)) (ht : t ∈ d.signCoreRight x Ω'') :
    s * t * s⁻¹ ∈ d.signCoreRight x Ω'' :=
  fun v ε hv => conj_mem_preimage_conj_incl d x hinv hv (ht v ε hv) s

/-- `signCoreLeft Ω'` is closed when `Ω'` is. -/
theorem isClosed_signCoreLeft {Ω' : Set ↥(d.restrictFix x hx).G} (hc : IsClosed Ω') :
    IsClosed (d.signCoreLeft hx Ω') := by
  rw [signCoreLeft_eq_iInter]
  exact isClosed_iInter fun w => isClosed_preimage_image_of_isClosedEmbedding
    (isClosedEmbedding_fixEmbed hx)
    ((continuous_const.mul (d.continuous_fixEmbed hx)).mul continuous_const) hc

/-- `signCoreRight Ω''` is closed when `Ω''` is. -/
theorem isClosed_signCoreRight {Ω'' : Set ↥(d.torusOf x)} (hc : IsClosed Ω'') :
    IsClosed (d.signCoreRight x Ω'') := by
  rw [signCoreRight_eq_iInter]
  exact isClosed_iInter fun p => isClosed_preimage_image_of_isClosedEmbedding
    (isClosedEmbedding_incl_torusOf d x) (continuous_const.mul
      ((continuous_const.mul ((GSpin.continuous_map _ _).comp continuous_subtypeVal)).mul
        continuous_const)) hc

/-- `signCoreLeft Ω'` is open when `Ω'` is open and `G'_x(F)`-invariant: the intersection is
over finitely many sets, one for each sign `(ε₁, ε₂) ∈ {±1}²`. -/
theorem isOpen_signCoreLeft
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {Ω' : Set ↥(d.restrictFix x hx).G}
    (hinv : ∀ g z : ↥(d.restrictFix x hx).G, z ∈ Ω' → g * z * g⁻¹ ∈ Ω') (ho : IsOpen Ω') :
    IsOpen (d.signCoreLeft hx Ω') := by
  rw [signCoreLeft_eq_iInter, ← sInter_range]
  have hfin : (range fun w : ↥(d.centralizerModAG (d.diag x)) =>
      (w : ↥d.G) * d.diag x * (w : ↥d.G)⁻¹).Finite := by
    refine ((((({1, -1} : Set Fˣ).toFinite.prod ({1, -1} : Set Fˣ).toFinite)).image
      fun e : Fˣ × Fˣ => d.scalarPair e.1 e.2 * d.diag x)).subset ?_
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    obtain ⟨ε₁, ε₂, h₁, h₂, e⟩ := d.exists_sign_of_mem_centralizerModAG_diag hw
    exact ⟨(ε₁, ε₂), ⟨by simpa using h₁, by simpa using h₂⟩, e.symm⟩
  refine (Set.finite_range_of_eq_of_eq _ _ hfin fun w w' e =>
    preimage_conj_fixEmbed_eq hx hss hinv w'.property e).isOpen_sInter ?_
  rintro _ ⟨w, rfl⟩
  obtain ⟨ε₁, ε₂, -, -, hε⟩ := d.exists_sign_of_mem_centralizerModAG_diag w.property
  exact isOpen_preimage_image_of_isEmbedding (isClosedEmbedding_fixEmbed hx).isEmbedding
    ((continuous_const.mul (d.continuous_fixEmbed hx)).mul continuous_const)
    (fun g' => (exists_fixEmbed_eq_conj hx hε g').imp fun _ e => e.symm) ho

include hx in
/-- `signCoreRight Ω''` is open when `Ω''` is open and `T_x(F)`-invariant: the intersection is
over finitely many sets, one for each sign `ε = ±1`. -/
theorem isOpen_signCoreRight
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {Ω'' : Set ↥(d.torusOf x)} (hinv : ∀ s t : ↥(d.torusOf x), t ∈ Ω'' → s * t * s⁻¹ ∈ Ω'')
    (ho : IsOpen Ω'') : IsOpen (d.signCoreRight x Ω'') := by
  rw [signCoreRight_eq_iInter, ← sInter_range]
  have hfin : (range fun p : {p : ↥(GSpin d.QV) × Fˣ //
      p.1 * d.incl x * p.1⁻¹ = scalarGSpin d.QV p.2 * d.incl x} =>
        scalarGSpin d.QV p.val.2).Finite := by
    refine (({scalarGSpin d.QV 1, scalarGSpin d.QV (-1)} : Set ↥(GSpin d.QV)).toFinite).subset ?_
    rintro _ ⟨p, rfl⟩
    rcases exists_sign_of_conj_incl p.property with h | h
    · exact Or.inl h
    · exact Or.inr h
  refine (Set.finite_range_of_eq_of_eq _ _ hfin fun p p' e =>
    preimage_conj_incl_eq d x hss hx hinv p.property p'.property e).isOpen_sInter ?_
  rintro _ ⟨p, rfl⟩
  exact isOpen_preimage_image_of_isEmbedding (isClosedEmbedding_incl_torusOf d x).isEmbedding
    (continuous_const.mul ((continuous_const.mul
      ((GSpin.continuous_map _ _).comp continuous_subtypeVal)).mul continuous_const))
    (fun t => (exists_incl_eq_scalar_mul_conj p.property t).imp fun _ e => e.symm) ho

/-- The left sign core of a set stable under the scalar pairs `(c₁, c₂)`, `cᵢ ∈ C`, is stable
under them. -/
theorem scalarPair_mul_mem_signCoreLeft {C : Set Fˣ} {Ω' : Set ↥(d.restrictFix x hx).G}
    (hC : ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ g' ∈ Ω', (d.restrictFix x hx).scalarPair c₁ c₂ * g' ∈ Ω')
    {c₁ c₂ : Fˣ} (h₁ : c₁ ∈ C) (h₂ : c₂ ∈ C) {g' : ↥(d.restrictFix x hx).G}
    (hg' : g' ∈ d.signCoreLeft hx Ω') :
    (d.restrictFix x hx).scalarPair c₁ c₂ * g' ∈ d.signCoreLeft hx Ω' := by
  intro w hw
  obtain ⟨g'', hg'', e⟩ := hg' w hw
  refine ⟨_, hC c₁ h₁ c₂ h₂ g'' hg'', ?_⟩
  have hz := Subgroup.mem_center_iff.mp (d.AG_le_center (d.scalarPair_mem_AG c₁ c₂)) w
  rw [map_mul, map_mul, fixEmbed_scalarPair, e, ← mul_assoc w, hz]
  group

/-- The right sign core of a `C`-stable set is `C`-stable. -/
theorem txScalar_mul_mem_signCoreRight {C : Set Fˣ} {Ω'' : Set ↥(d.torusOf x)}
    (hC : ∀ c ∈ C, ∀ t ∈ Ω'', d.txScalar x c * t ∈ Ω'') {c : Fˣ} (hc : c ∈ C)
    {t : ↥(d.torusOf x)} (ht : t ∈ d.signCoreRight x Ω'') :
    d.txScalar x c * t ∈ d.signCoreRight x Ω'' := by
  intro v ε hv
  obtain ⟨u, hu, e⟩ := ht v ε hv
  have e' : d.incl (u : ↥(GSpin d.QW)) = _ := e
  refine ⟨_, hC c hc u hu, ?_⟩
  have hz : ∀ (a : Fˣ) (y : ↥(GSpin d.QV)), y * scalarGSpin d.QV a = scalarGSpin d.QV a * y :=
    fun a y => Subgroup.mem_center_iff.mp (scalarGSpin_mem_center d.QV a) y
  change d.incl ((d.txScalar x c : ↥(GSpin d.QW)) * u) = _
  rw [Subgroup.coe_mul, coe_txScalar, map_mul, map_mul, incl_scalarGSpin, e',
    ← mul_assoc v (scalarGSpin d.QV c), hz c v]
  calc scalarGSpin d.QV c * (scalarGSpin d.QV ε * (v * d.incl (t : ↥(GSpin d.QW)) * v⁻¹)) =
      scalarGSpin d.QV ε * scalarGSpin d.QV c * (v * d.incl (t : ↥(GSpin d.QW)) * v⁻¹) := by
        rw [← mul_assoc, hz]
    _ = _ := by group

/-- `x ∈ signCoreRight Ω''` when `x ∈ Ω''` (the sign `ε` satisfies `ε² = 1` on `GSpin(V)`). -/
theorem self_mem_signCoreRight {Ω'' : Set ↥(d.torusOf x)}
    (hxm : (⟨x, d.self_mem_torusOf x⟩ : ↥(d.torusOf x)) ∈ Ω'') :
    (⟨x, d.self_mem_torusOf x⟩ : ↥(d.torusOf x)) ∈ d.signCoreRight x Ω'' := by
  intro v ε hv
  have hsq : scalarGSpin d.QV ε * scalarGSpin d.QV ε = 1 := by
    rcases exists_sign_of_conj_incl hv with h | h <;> rw [h, ← map_mul] <;> simp
  refine ⟨_, hxm, ?_⟩
  change d.incl x = scalarGSpin d.QV ε * (v * d.incl x * v⁻¹)
  rw [hv, ← mul_assoc, hsq, one_mul]

end Core

section Exists

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- **The sign cores of a product good domain form a product good domain** (`F`
non-archimedean); they are stable (`isDiagSignDomain_signCore`). -/
theorem IsDiagProductDomain.signCore
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (h : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') :
    d.IsDiagProductDomain hx N N' N'' (d.signCoreLeft hx Ω') (d.signCoreRight x Ω'') :=
  h.of_subset hss (one_mem_signCoreLeft hx h.one_mem_left)
    (signCoreLeft_subset hx Ω') (isOpen_signCoreLeft hx hss h.conj_mem_left h.isOpen_left)
    (isClosed_signCoreLeft hx h.isClosed_left) (conj_mem_signCoreLeft hx h.conj_mem_left)
    (self_mem_signCoreRight h.self_mem_right) (signCoreRight_subset Ω'')
    (isOpen_signCoreRight hx hss h.conj_mem_right h.isOpen_right)
    (isClosed_signCoreRight h.isClosed_right) (conj_mem_signCoreRight h.conj_mem_right)

/-- **Product good domains stable under `Z̃_G(diag x)`** (`F` non-archimedean): inside any
neighbourhoods `N ∋ diag x`, `N' ∋ 1`, `N'' ∋ x` there is a product good domain `(Ω', Ω'')`
(`IsDiagProductDomain`) whose factors are stable under the maps induced by `Z̃_G(diag x)`
(`IsDiagSignDomain`), so that `Ω_x = ι(Ω') (Ω'' × incl Ω'')` is stable under
`y ↦ a⁻¹ w y w⁻¹` (`IsDiagSignDomain.isDiagSignStable`).  Proof: replace the factors of
`exists_isDiagProductDomain` by their sign cores, which are finite intersections. -/
theorem exists_isDiagProductDomain_isDiagSignDomain
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {N : Set ↥d.G} (hN : N ∈ 𝓝 (d.diag x))
    {N' : Set ↥(d.restrictFix x hx).G} (hN' : N' ∈ 𝓝 1)
    {N'' : Set ↥(d.torusOf x)} (hN'' : N'' ∈ 𝓝 ⟨x, d.self_mem_torusOf x⟩) :
    ∃ Ω' Ω'', d.IsDiagProductDomain hx N N' N'' Ω' Ω'' ∧ d.IsDiagSignDomain hx Ω' Ω'' := by
  obtain ⟨Ω', Ω'', h⟩ := d.exists_isDiagProductDomain hx hss hN hN' hN''
  exact ⟨_, _, h.signCore hx hss, isDiagSignDomain_signCore hx _ _⟩

end Exists

end GGPData

end GSpinGGP
