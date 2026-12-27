/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.NearCentralizer
import GSpinGGP.TraceFormula.GoodNhdNonEll
import GSpinGGP.TraceFormula.TxSlices
import GSpinGGP.TraceFormula.UnipotentExp

/-!
# Local structure of `T_x(F)` near a semisimple point

Let `x ∈ GSpin(W)(F)` be semisimple with `W'_x` nondegenerate.  The group `T_x = H''_x`
(`torusOf`) is in general not commutative, so the local study of functions on `T_x(F)` needs the
Jordan decomposition and invariant neighbourhoods of its semisimple elements.  Both are deduced from
the corresponding facts for `G(F)` through `t ↦ (t, incl x) = centProd (1, t, x)`, on which
`centProd (g', s₁, s₂)` acts by conjugation of `t` by `s₁` (`centProd_conj_centProd_one_torus`).

* `exists_eq_mul_expA_nilpotent_tx`: `k = s e^N` with `s ∈ T_x(F)` semisimple and `N ∈ 𝔰_{x, s}`
  nilpotent.
* `exists_tx_conj_mem_of_semisimplePart`, `semisimplePart_mem_and_mem_of_semisimplePart_tx`: `s` is
  a limit of `T_x(F)`-conjugates of `k`; consequences for open and for closed invariant sets.
* `exists_txClopen_forall_eq_conj_mul_expA`: open and closed invariant neighbourhoods of a
  semisimple `s₁` made of conjugates of `s₁ e^Z`, `Z ∈ 𝔱_{x, s₁}` small.

These are used for the decomposition of quasi-characters on
`Ω_x = Ω'_x × (Ω''_x × Ω''_x)` (Beuzart-Plessis, Astérisque 418, Prop. 4.4.1(v) and proof of
Prop. 11.6.1, p. 250).
-/

noncomputable section

open CliffordAlgebra Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)}

/-- **Jordan decomposition with a logarithm in `T_x(F)`**: every `k ∈ T_x(F)` is `s e^N` with
`s ∈ T_x(F)` semisimple and `N ∈ 𝔰_{x, s}` nilpotent.  These are the `W`-components of the
decomposition of `diag k` in `G(F)` (`exists_eq_mul_expA_nilpotent_adjoin`); they lie in `F[k]`, so
they commute with `x` and with `ι(W'_x)`.

Proved here for non-archimedean `F`; real counterpart: the same statement. -/
theorem exists_eq_mul_expA_nilpotent_tx (k : ↥(d.torusOf x)) :
    ∃ s : ↥(d.torusOf x), IsSS F (d.txU s : CliffordAlgebra d.QW) ∧
      ∃ N : CliffordAlgebra d.QW, N ∈ d.txS s ∧ IsNilpotent N ∧
        (d.txU k : CliffordAlgebra d.QW) = (d.txU s : CliffordAlgebra d.QW) * expA F N := by
  obtain ⟨sG, hss, hsadj, N, hNadj, hN, hNnil, hk⟩ :=
    exists_eq_mul_expA_nilpotent_adjoin d (d.diag (k : ↥(GSpin d.QW)))
  let π := AlgHom.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)
  -- the `W`-components of `F[diag k]` lie in `F[k]`, so they commute with everything `k` does
  have hadj : ∀ {Z : d.ambient},
      Z ∈ Algebra.adjoin F {(((d.diag (k : ↥(GSpin d.QW)) : ↥d.G) : d.ambientˣ) : d.ambient)} →
      ∀ {y : CliffordAlgebra d.QW}, Commute (d.txU k : CliffordAlgebra d.QW) y →
        Commute Z.1 y := fun {Z} hZ {y} hy =>
    (Algebra.commute_of_mem_adjoin_singleton_of_commute
      ((AlgHom.map_adjoin_singleton π _).le (Subalgebra.mem_map.2 ⟨Z, hZ, rfl⟩)) hy.symm).symm
  have hkx : Commute (d.txU k : CliffordAlgebra d.QW) (x : (CliffordAlgebra d.QW)ˣ) :=
    congrArg (fun g : ↥(GSpin d.QW) => ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
      (Subgroup.mem_centralizer_singleton_iff.mp k.property.1)
  have hkw : ∀ w ∈ fixedSub x, Commute (d.txU k : CliffordAlgebra d.QW) (ι d.QW w) := fun w hw =>
    (mem_fixedSub_iff_commute_ι _ w).1 ((GSpinGGP.mem_fixedSub_iff _ w).2 (k.property.2 w hw))
  have hsT : d.fst sG ∈ d.torusOf x :=
    ⟨Subgroup.mem_centralizer_singleton_iff.mpr (Subtype.ext (Units.ext (hadj hsadj hkx).eq)),
      fun w hw => (GSpinGGP.mem_fixedSub_iff _ w).1
        ((mem_fixedSub_iff_commute_ι _ w).2 (hadj hsadj (hkw w hw)).eq)⟩
  obtain ⟨hNl, hNs⟩ := mem_lieCentralizer.mp hN
  have hN1 : IsNilpotent N.1 := hNnil.map π
  refine ⟨⟨d.fst sG, hsT⟩, isSS_algHom π hss, N.1, mem_lieCentralizer.mpr
    ⟨⟨mem_lieTx.mpr ⟨hNl.1, (hadj hNadj hkx).eq, fun w hw => ι_injective d.QW ?_⟩,
      mem_soSub_of_isNilpotent hNl.1 hN1⟩, congrArg Prod.fst hNs⟩, hN1, ?_⟩
  · rw [ι_adV hNl.1 w, (hadj hNadj (hkw w hw)).eq, sub_self, map_zero]
  · exact (congrArg Prod.fst hk).trans
      (congrArg (((sG : d.ambientˣ) : d.ambient).1 * ·) (map_expA_of_isNilpotent π hNnil))

variable (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

omit [IsUltrametricDist F] in
/-- The `W`-component of `centProd (1, t, x) = (t, incl x)` is `t`. -/
private theorem fst_centProd_one_torus (t : ↥(d.torusOf x)) :
    d.fst (d.centProd hx (1, (t, ⟨x, d.self_mem_torusOf x⟩))) = t := by
  rw [centProd_one_torus, fst_pair]

/-- **Jordan contraction in `T_x(F)`**: let `k = s e^N` be the Jordan decomposition of
`k ∈ T_x(F)`, and assume that the centralizer of `(k, incl x) = centProd (1, k, x)` in the algebra
`C(W) × C(V)` lies in that of `diag x` (true on small product good domains,
`exists_nhds_isDiagProductDomain_hcent_ambient`).  Then `s` is a limit of `T_x(F)`-conjugates
of `k`.

The Jordan decomposition of `(k, incl x)` is `(s, incl x) e^{(N, 0)}`.  Elements `g ∈ G(F)`
commuting with `(s, incl x)` contract it to `(s, incl x)`
(`exists_commute_conj_mem_of_semisimplePart`); they commute with `diag x`
(`commute_of_commute_of_mul_unipotent`), so `g = centProd (a', h, h₂)`, which acts on
`(k, incl x)` as conjugation of `k` by `h ∈ T_x(F)`.

Proved here for non-archimedean `F`; real counterpart: the same statement (over any local field
`α² N` is conjugate to `N` under the centralizer of `s`, by Jacobson–Morozov). -/
theorem exists_tx_conj_mem_of_semisimplePart
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {k s : ↥(d.torusOf x)} (hs : IsSS F (d.txU s : CliffordAlgebra d.QW))
    {N : CliffordAlgebra d.QW} (hN : N ∈ d.txS s) (hNnil : IsNilpotent N)
    (hk : (d.txU k : CliffordAlgebra d.QW) = (d.txU s : CliffordAlgebra d.QW) * expA F N)
    (hcent : ∀ Z : d.ambient,
      Commute Z (((d.centProd hx (1, (k, ⟨x, d.self_mem_torusOf x⟩)) : ↥d.G) : d.ambientˣ) :
        d.ambient) → Commute Z (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient))
    {U : Set ↥(d.torusOf x)} (hU : U ∈ 𝓝 s) :
    ∃ h : ↥(d.torusOf x), h * k * h⁻¹ ∈ U := by
  let e : ↥(d.torusOf x) → ↥d.G := fun t => d.centProd hx (1, (t, ⟨x, d.self_mem_torusOf x⟩))
  have hfst : ∀ t, d.fst (e t) = t := d.fst_centProd_one_torus hx
  -- `e k = e s · exp (N, 0)`, the Jordan decomposition of `e k`
  let N' : d.ambient := (N, 0)
  have hN'nil : IsNilpotent N' := isNilpotent_prod_iff.mpr ⟨hNnil, IsNilpotent.zero⟩
  have hexp : expA F N' = (expA F N, 1) := Prod.ext
    (map_expA_of_isNilpotent (AlgHom.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) hN'nil)
    ((map_expA_of_isNilpotent (AlgHom.snd F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV))
      hN'nil).trans (expA_zero_eq_one F))
  obtain ⟨hNT, hNs⟩ := mem_lieCentralizer.mp hN
  have hesV : ∀ t : ↥(d.torusOf x), (((e t : ↥d.G) : d.ambientˣ) : d.ambient) =
      ((d.txU t : CliffordAlgebra d.QW), (((d.incl x : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) :
        CliffordAlgebra d.QV)) := fun t => by
    change (((d.centProd hx (1, (t, ⟨x, d.self_mem_torusOf x⟩)) : ↥d.G) : d.ambientˣ) :
      d.ambient) = _
    rw [centProd_one_torus]; rfl
  have hek : (((e k : ↥d.G) : d.ambientˣ) : d.ambient) =
      (((e s : ↥d.G) : d.ambientˣ) : d.ambient) * expA F N' := by
    rw [hesV, hesV, hexp, hk]; exact Prod.ext rfl (mul_one _).symm
  have hsN' : Commute (((e s : ↥d.G) : d.ambientˣ) : d.ambient) N' := by
    rw [hesV]; exact Prod.ext hNs (by simp [N'])
  have hN' : N' ∈ lieCentralizer d.lie (((e s : ↥d.G) : d.ambientˣ) : d.ambient) :=
    mem_lieCentralizer.mpr ⟨⟨hNT.2.1, zero_mem _⟩, hsN'.eq⟩
  have hess : IsSS F (((e s : ↥d.G) : d.ambientˣ) : d.ambient) :=
    d.isSS_centProd hx 1 s ⟨x, d.self_mem_torusOf x⟩ (isSS_one F) hs hxss
  -- `Z (e s) ⊆ Z (diag x)`
  have hu : (((((e s)⁻¹ * e k : ↥d.G) : d.ambientˣ)) : d.ambient) = expA F N' := by
    simp [hek]
  have hcs : ∀ Z : d.ambient, Commute Z (((e s : ↥d.G) : d.ambientˣ) : d.ambient) →
      Commute Z (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) := fun Z hZ => by
    have h1 := d.commute_centProd_diag hx hxss (1, (s, ⟨x, d.self_mem_torusOf x⟩))
    have h2 := d.commute_centProd_diag hx hxss (1, (k, ⟨x, d.self_mem_torusOf x⟩))
    refine commute_of_commute_of_mul_unipotent (isSS_diag_of_isSS d hxss)
      (p := (e s : d.ambientˣ)) (u := (((e s)⁻¹ * e k : ↥d.G) : d.ambientˣ)) ?_ h1 ?_ ?_ ?_ hZ
    · rw [hu]; exact commute_expA_of_commute hsN'
    · simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
      exact h1.units_inv_left.mul_left h2
    · rw [hu]; exact isNilpotent_expA_sub_one hN'nil
    · intro Z hZ
      rw [hu, ← hek] at hZ
      exact hcent Z hZ
  -- pull `U` back to `G` along the `W`-component
  obtain ⟨V, hV, hVU⟩ := mem_nhds_subtype _ _ _ |>.1 hU
  have hV' : d.fst ⁻¹' V ∈ 𝓝 (e s) :=
    d.continuous_fst.continuousAt.preimage_mem_nhds (by rwa [hfst])
  obtain ⟨g, hgs, hg⟩ := exists_commute_conj_mem_of_semisimplePart d hess hN' hN'nil hek hV'
  have hgx : g ∈ (d.centProd hx).range := by
    rw [d.range_centProd hx hxss]
    exact Subgroup.mem_centralizer_singleton_iff.mpr (Subtype.ext (Units.ext
      (hcs _ (congrArg (fun y : ↥d.G => ((y : d.ambientˣ) : d.ambient)) hgs)).eq))
  obtain ⟨q, rfl⟩ := hgx
  refine ⟨q.2.1, hVU ?_⟩
  have h := d.centProd_conj_centProd_one_torus hx q k
  change d.fst (d.centProd hx q * e k * (d.centProd hx q)⁻¹) ∈ V at hg
  rw [show d.centProd hx q * e k * (d.centProd hx q)⁻¹ = _ from h] at hg
  rwa [d.fst_centProd_one_torus hx] at hg

/-- **Invariant sets and semisimple parts in `T_x(F)`**, for `k = s e^N` as in
`exists_tx_conj_mem_of_semisimplePart`: a closed invariant set containing `k` contains `s`, and an
open invariant set containing `s` contains `k`.

Proved here for non-archimedean `F`; real counterpart: the same statement. -/
theorem semisimplePart_mem_and_mem_of_semisimplePart_tx
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {k s : ↥(d.torusOf x)} (hs : IsSS F (d.txU s : CliffordAlgebra d.QW))
    {N : CliffordAlgebra d.QW} (hN : N ∈ d.txS s) (hNnil : IsNilpotent N)
    (hk : (d.txU k : CliffordAlgebra d.QW) = (d.txU s : CliffordAlgebra d.QW) * expA F N)
    (hcent : ∀ Z : d.ambient,
      Commute Z (((d.centProd hx (1, (k, ⟨x, d.self_mem_torusOf x⟩)) : ↥d.G) : d.ambientˣ) :
        d.ambient) → Commute Z (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient)) :
    (∀ {S : Set ↥(d.torusOf x)}, IsClosed S →
      (∀ h t, t ∈ S → h * t * h⁻¹ ∈ S) → k ∈ S → s ∈ S) ∧
    (∀ {S : Set ↥(d.torusOf x)}, IsOpen S →
      (∀ h t, t ∈ S → h * t * h⁻¹ ∈ S) → s ∈ S → k ∈ S) := by
  have key := fun {U} hU =>
    d.exists_tx_conj_mem_of_semisimplePart hx hxss hs hN hNnil hk hcent (U := U) hU
  refine ⟨fun {S} hSc hSi hkS => hSc.closure_subset (mem_closure_iff_nhds.2 fun U hU => ?_),
    fun {S} hSo hSi hsS => ?_⟩
  · obtain ⟨h, hh⟩ := key hU
    exact ⟨_, hh, hSi h k hkS⟩
  · obtain ⟨h, hh⟩ := key (hSo.mem_nhds hsS)
    have := hSi h⁻¹ _ hh
    rwa [show h⁻¹ * (h * k * h⁻¹) * h⁻¹⁻¹ = k by group] at this

/-- **Invariant open and closed neighbourhoods of a semisimple point of `T_x(F)`**: for a product
good domain `(Ω', Ω'')` and `s₁ ∈ Ω''` semisimple, there is an open and closed, `T_x(F)`-invariant
`Ω₁` with `s₁ ∈ Ω₁ ⊆ Ω''`, all of whose elements are `k₁ (s₁ e^{Z₁}) k₁⁻¹` with `k₁ ∈ T_x(F)`,
`Z₁ ∈ 𝔱_{x, s₁}` small and `e^{Z₁} ∈ T_x(F)`.

`Ω₁` is the slice `{t ∈ Ω'' : (t, incl x) ∈ Ω}` of such a set `Ω ⊆ G(F)` at
`(s₁, incl x) = centProd (1, s₁, x)` (`exists_isOpen_isClosed_forall_eq_conj_mul_expA`).  If
`(t, incl x) = g ((s₁, incl x) e^X) g⁻¹`, the rigidity of the good domain puts `g` in `G_x(F)`, so
`g = centProd (a, k₁, k₂)` and `Z₁` is the `W`-component of `X`.

Non-archimedean, as the sets are open and closed.  Real counterpart: open `G`-good neighbourhoods
(Beuzart-Plessis, Astérisque 418, §3.2, p. 63). -/
theorem exists_txClopen_forall_eq_conj_mul_expA
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {M : Set ↥d.G} {M' : Set ↥(d.restrictFix x hx).G} {M'' : Set ↥(d.torusOf x)}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (hP : d.IsDiagProductDomain hx M M' M'' Ω' Ω'')
    {s₁ : ↥(d.torusOf x)} (hs₁ : s₁ ∈ Ω'') (hs₁ss : IsSS F (d.txU s₁ : CliffordAlgebra d.QW))
    {ω₀ : Set (CliffordAlgebra d.QW)} (hω₀ : ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW)) :
    ∃ Ω₁ : Set ↥(d.torusOf x), IsOpen Ω₁ ∧ IsClosed Ω₁ ∧
      (∀ k t : ↥(d.torusOf x), t ∈ Ω₁ → k * t * k⁻¹ ∈ Ω₁) ∧ Ω₁ ⊆ Ω'' ∧ s₁ ∈ Ω₁ ∧
      ∀ t ∈ Ω₁, ∃ (k₁ z₁ : ↥(d.torusOf x)) (Z₁ : CliffordAlgebra d.QW),
        z₁ * s₁ = s₁ * z₁ ∧ t = k₁ * (s₁ * z₁) * k₁⁻¹ ∧ Z₁ ∈ ω₀ ∧ Z₁ ∈ d.txT s₁ ∧
        (d.txU z₁ : CliffordAlgebra d.QW) = expA F Z₁ := by
  let e : ↥(d.torusOf x) → ↥d.G := fun t => d.centProd hx (1, (t, ⟨x, d.self_mem_torusOf x⟩))
  have hec : Continuous e := (d.continuous_centProd hx).comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hfst : ∀ t, d.fst (e t) = t := d.fst_centProd_one_torus hx
  have heΩ : ∀ t ∈ Ω'', e t ∈ d.centProdSet hx Ω' Ω'' := fun t ht =>
    ⟨_, ⟨hP.one_mem_left, ht, hP.self_mem_right⟩, rfl⟩
  have hgood := hP.isGoodDomain
  have hess : IsSS F (((e s₁ : ↥d.G) : d.ambientˣ) : d.ambient) :=
    d.isSS_centProd hx 1 s₁ ⟨x, d.self_mem_torusOf x⟩ (isSS_one F) hs₁ss hxss
  -- a neighbourhood of `e s₁` in `G` meeting `G_x` inside the good domain
  obtain ⟨V, hV, hVΩ⟩ := mem_nhds_subtype _ _ _ |>.1
    (hgood.isOpen.mem_nhds (x := (⟨e s₁, Subgroup.mem_centralizer_singleton_iff.mpr
      (hgood.commute _ (heΩ _ hs₁))⟩ : ↥(Subgroup.centralizer ({d.diag x} : Set ↥d.G))))
      (heΩ _ hs₁))
  have hc1 : Tendsto (fun X : d.ambient => X.1) (𝓝 0) (𝓝 0) := _root_.continuous_fst.tendsto _
  have hω : ∀ᶠ X in 𝓝 (0 : d.ambient), X.1 ∈ ω₀ ∧
      (∀ t ∈ d.txAmb x, (t : CliffordAlgebra d.QW) = expA F X.1 → X.1 ∈ d.lieTx x) ∧
      (expA F X).1 = expA F X.1 ∧
      ∀ y : ↥d.G, ((y : d.ambientˣ) : d.ambient) =
        (((e s₁ : ↥d.G) : d.ambientˣ) : d.ambient) * expA F X → y ∈ V :=
    (hc1.eventually hω₀).and ((hc1.eventually d.eventually_mem_lieTx_of_expA_mem).and
      ((eventually_map_expA (F := F)
        (LinearMap.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV))
          (fun X n => Prod.pow_fst X n)).and (eventually_mul_expA_mem F hV)))
  obtain ⟨Ω, hΩo, hΩc, hΩinv, -, hsΩ, hΩ⟩ :=
    exists_isOpen_isClosed_forall_eq_conj_mul_expA d (e s₁) hess hω
  refine ⟨Ω'' ∩ e ⁻¹' Ω, hP.isOpen_right.inter (hΩo.preimage hec),
    hP.isClosed_right.inter (hΩc.preimage hec), fun k t ht => ⟨hP.conj_mem_right k t ht.1, ?_⟩,
    Set.inter_subset_left, ⟨hs₁, hsΩ⟩, fun t ht => ?_⟩
  · have := hΩinv (d.centProd hx (1, (k, 1))) _ ht.2
    rwa [show d.centProd hx (1, (k, 1)) * e t * (d.centProd hx (1, (k, 1)))⁻¹ = _ from
      d.centProd_conj_centProd_one_torus hx _ t] at this
  obtain ⟨g, z, hz, htg, X, ⟨hXω, hXT, hX1, hXV⟩, hXs, hzX⟩ := hΩ _ ht.2
  -- `z` and `g` centralize `diag x` by rigidity of the good domain
  have hzx : z * d.diag x = d.diag x * z := hgood.commute_of_conj_mem z _ (heΩ _ hs₁) (by
    rw [hz, mul_inv_cancel_right]; exact heΩ _ hs₁)
  have hszx : (e s₁ * z) * d.diag x = d.diag x * (e s₁ * z) :=
    ((show Commute (e s₁) (d.diag x) from hgood.commute _ (heΩ _ hs₁)).mul_left hzx).eq
  have hsz : e s₁ * z ∈ d.centProdSet hx Ω' Ω'' :=
    hVΩ (a := ⟨e s₁ * z, Subgroup.mem_centralizer_singleton_iff.mpr hszx⟩)
      (hXV _ (by rw [Subgroup.coe_mul, Units.val_mul, hzX]))
  have hgx : g * d.diag x = d.diag x * g :=
    hgood.commute_of_conj_mem g _ hsz (htg ▸ heΩ _ ht.1)
  have hrange : ∀ y : ↥d.G, y * d.diag x = d.diag x * y → ∃ q, d.centProd hx q = y := fun y hy =>
    show y ∈ (d.centProd hx).range by
      rw [d.range_centProd hx hxss]; exact Subgroup.mem_centralizer_singleton_iff.mpr hy
  obtain ⟨⟨a, k₁, k₂⟩, rfl⟩ := hrange g hgx
  -- `e⁻¹` of `g⁻¹ (e t) g = e s₁ · z`: `z` has `W`-component in `T_x`
  have hconj := d.centProd_conj_centProd_one_torus hx (a, (k₁, k₂))⁻¹ t
  have hfz : (s₁ : ↥(GSpin d.QW)) * d.fst z =
      ((k₁⁻¹ * t * k₁ : ↥(d.torusOf x)) : ↥(GSpin d.QW)) := by
    have h1 : e (k₁⁻¹ * t * k₁) = e s₁ * z := by
      calc e (k₁⁻¹ * t * k₁) = e (k₁⁻¹ * t * k₁⁻¹⁻¹) := by rw [inv_inv]
        _ = d.centProd hx (a, (k₁, k₂))⁻¹ * e t * (d.centProd hx (a, (k₁, k₂))⁻¹)⁻¹ := hconj.symm
        _ = e s₁ * z := by rw [htg, map_inv]; group
    have h2 := congrArg d.fst h1
    rwa [map_mul, hfst, hfst, eq_comm] at h2
  let z₁ : ↥(d.torusOf x) := s₁⁻¹ * (k₁⁻¹ * t * k₁)
  have hz₁ : (z₁ : ↥(GSpin d.QW)) = d.fst z := by
    change (s₁ : ↥(GSpin d.QW))⁻¹ * ((k₁⁻¹ * t * k₁ : ↥(d.torusOf x)) : ↥(GSpin d.QW)) = _
    rw [← hfz, inv_mul_cancel_left]
  have hz₁X : (d.txU z₁ : CliffordAlgebra d.QW) = expA F X.1 := by
    rw [← hX1, ← hzX]
    exact congrArg (fun y : ↥(GSpin d.QW) => ((y : (CliffordAlgebra d.QW)ˣ) :
      CliffordAlgebra d.QW)) hz₁
  refine ⟨k₁, z₁, X.1, Subtype.ext ?_, by simp only [z₁]; group, hXω,
    mem_lieCentralizer.mpr ⟨hXT _ (d.txAmbEquiv x z₁).property hz₁X, ?_⟩, hz₁X⟩
  · have := congrArg d.fst hz
    rwa [map_mul, map_mul, hfst, ← hz₁] at this
  · have h1 := congrArg Prod.fst (mem_lieCentralizer.mp hXs).2
    have h2 := congrArg (fun y : ↥(GSpin d.QW) => ((y : (CliffordAlgebra d.QW)ˣ) :
      CliffordAlgebra d.QW)) (hfst s₁)
    change (d.txU s₁ : CliffordAlgebra d.QW) * X.1 = X.1 * (d.txU s₁ : CliffordAlgebra d.QW)
    rw [show (d.txU s₁ : CliffordAlgebra d.QW) = _ from h2.symm]
    exact h1

end GGPData

end GSpinGGP
