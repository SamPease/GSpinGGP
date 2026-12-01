/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.TorusEmbed
import GSpinGGP.GGP.TorusCount
import GSpinGGP.Foundations.SubgroupTransport

/-!
# The map of torus classes for `m_geom` of an induced character

For an isometric embedding `j : W̃ → W` (the first space of a Levi datum, Thesis §5.1.2, §9.3) and
`μ = GSpin.map j`, the map `gammaClassMap j : Γ(G̃,H̃)/conj → Γ(G,H)/conj` (`GGP/TorusEmbed.lean`)
is intended to regroup the class sum of `m_{geom,s}` (Thesis Lemma 7.3.1; for special orthogonal
groups Waldspurger, *Une formule intégrale reliée à la conjecture locale de Gross–Prasad, 2e partie*,
arXiv 0904.0314, §7.2, Lemme, (5)–(8)).

* `exists_conj_out_gammaClassMap`: the representative torus of `φ[T]` is conjugate to `μ(T)`.
* `mem_range_gammaClassMap_iff`: a class of `Γ(G,H)` is in the image iff its torus is conjugate into
  `μ(GSpin(W̃))`.
* `torusIntegral_map_eq_integral`: the integral over `μ(T)(F)/A(F)` is an integral over `T(F)/A(F)`
  (probability Haar measures correspond).
* `card_conjOn_eq_sum_fibre`: the orbit count over a fibre of `φ`: the `y ∈ Γ(G̃,H̃)` with `μ y`
  conjugate to `μ t₀` form `|W(c₀)| Σ_{c ∈ φ⁻¹(c₀)} |W(c)|⁻¹` classes.
-/

open MeasureTheory

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {d d' : GGPData F} (j : d'.QW →qᵢ d.QW)

/-- The chosen representative torus of `φ[T]` is `GSpin(W)(F)`-conjugate to `μ(T_c)`. -/
theorem exists_conj_out_gammaClassMap (c : GammaClass d') :
    ∃ g : ↥(GSpin d.QW), (Quot.out (gammaClassMap j c)).val =
      ((Quot.out c).val.map (GSpin.map j d'.nondeg)).map (MulAut.conj g).toMonoidHom := by
  have h1 : gammaClassMap j c = Quot.mk _ (gammaTorusMap j (Quot.out c)) := by
    conv_lhs => rw [← Quot.out_eq (c : Quot d'.TorusConj)]
    rfl
  have h : Quot.mk d.TorusConj (gammaTorusMap j (Quot.out c)) =
      Quot.mk _ (Quot.out (gammaClassMap j c)) := by
    rw [← h1]; exact (Quot.out_eq (gammaClassMap j c : Quot d.TorusConj)).symm
  exact torusConj_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- **Classes in the image of `φ`**: a class `c` of `Γ(G,H)` is `φ` of a class of `Γ(G̃,H̃)` iff a
conjugate of its torus lies in `μ(GSpin(W̃))`. -/
theorem mem_range_gammaClassMap_iff (c : GammaClass d) :
    c ∈ Set.range (gammaClassMap j) ↔
      ∃ g : ↥(GSpin d.QW), (Quot.out c).val.map (MulAut.conj g).toMonoidHom ≤
        (GSpin.map j d'.nondeg).range := by
  constructor
  · rintro ⟨c', rfl⟩
    obtain ⟨g, hg⟩ := exists_conj_out_gammaClassMap j c'
    refine ⟨g⁻¹, ?_⟩
    rw [hg, Subgroup.map_map]
    rintro _ ⟨t, ⟨t', -, rfl⟩, rfl⟩
    exact ⟨t', by simp [MulAut.conj_apply]; group⟩
  · rintro ⟨g, hg⟩
    obtain ⟨x, hx, hxT⟩ := (Quot.out c).property
    have hy : g * x * g⁻¹ ∈ (GSpin.map j d'.nondeg).range :=
      hg ⟨x, hxT ▸ d.self_mem_torusOf x, rfl⟩
    obtain ⟨y, hy⟩ := hy
    have hyΓ : d'.IsGammaElt y := by
      rw [← isGammaElt_map_iff j, hy]; exact d.isGammaElt_conj hx g
    refine ⟨Quot.mk d'.TorusConj (⟨d'.torusOf y, y, hyΓ, rfl⟩ : d'.GammaTorus), ?_⟩
    change Quot.mk d.TorusConj (gammaTorusMap j _) = c
    conv_rhs => rw [← Quot.out_eq (c : Quot d.TorusConj)]
    refine (Quot.sound ⟨g, ?_⟩).symm
    change (d'.torusOf y).map (GSpin.map j d'.nondeg) = _
    rw [← torusOf_map, hy, torusOf_conj, hxT]

/-- **The integral over `μ(T)(F)/A(F)` as an integral over `T(F)/A(F)`**: `torusMapEquiv` induces an
isomorphism `T(F)/A(F) ≃ μ(T)(F)/A(F)` of topological groups, which carries probability Haar measure
to probability Haar measure (`map_probHaar`; if the quotients are not
compact both measures are `0`).
The representative of an image coset differs from the image of a representative by a scalar, hence
the hypothesis `hinv`. -/
theorem torusIntegral_map_eq_integral (ψ : NontrivialAddChar F) (θ : ↥d.G → ℂ) (s : ℝ)
    (T : Subgroup ↥(GSpin d'.QW))
    (hinv : ∀ t ∈ T.map (GSpin.map j d'.nondeg), ∀ c : Fˣ,
      gammaIntegrand ψ d θ (T.map (GSpin.map j d'.nondeg)) s (t * scalarGSpin d.QW c) =
        gammaIntegrand ψ d θ (T.map (GSpin.map j d'.nondeg)) s t) :
    letI : MeasurableSpace (d'.TorusQuot T) := borel _
    haveI : BorelSpace (d'.TorusQuot T) := ⟨rfl⟩
    torusIntegral ψ d θ (T.map (GSpin.map j d'.nondeg)) s =
      ∫ q, gammaIntegrand ψ d θ (T.map (GSpin.map j d'.nondeg)) s
        (GSpin.map j d'.nondeg (Quotient.out q : ↥T)) ∂(probHaar (d'.TorusQuot T)) := by
  let _ : MeasurableSpace (d'.TorusQuot T) := borel _
  have _ : BorelSpace (d'.TorusQuot T) := ⟨rfl⟩
  set T₂ := T.map (GSpin.map j d'.nondeg) with hT₂
  let _ : MeasurableSpace (d.TorusQuot T₂) := borel _
  have _ : BorelSpace (d.TorusQuot T₂) := ⟨rfl⟩
  set f : ↥(GSpin d.QW) → ℂ := gammaIntegrand ψ d θ T₂ s with hf
  change (∫ q, f ((Quotient.out q : ↥T₂) : ↥(GSpin d.QW)) ∂(probHaar (d.TorusQuot T₂))) = _
  by_cases hcpt : CompactSpace (d'.TorusQuot T)
  · have := hcpt
    have : CompactSpace (d.TorusQuot T₂) := (compactSpace_torusQuot_map_iff j T).2 hcpt
    let E := (torusMapEquiv j T).quotientCongr _ _ (scalarsIn_map_torusMapEquiv j T)
    have hval : ∀ q : d'.TorusQuot T,
        f ((Quotient.out (E q) : ↥T₂) : ↥(GSpin d.QW)) =
          f (GSpin.map j d'.nondeg (Quotient.out q : ↥T)) := by
      intro q
      have hq : ((torusMapEquiv j T (Quotient.out q) : ↥T₂) : d.TorusQuot T₂) = E q := by
        conv_rhs => rw [← QuotientGroup.out_eq' q]
        exact ((torusMapEquiv j T).quotientCongr_mk _ _ (scalarsIn_map_torusMapEquiv j T) _).symm
      have h := QuotientGroup.leftRel_apply.mp
        (Quotient.exact (hq.trans (QuotientGroup.out_eq' _).symm))
      obtain ⟨c, hc⟩ := (Subgroup.mem_subgroupOf).mp h
      have hout : ((Quotient.out (E q) : ↥T₂) : ↥(GSpin d.QW)) =
          GSpin.map j d'.nondeg (Quotient.out q : ↥T) * scalarGSpin d.QW c := by
        rw [hc]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_torusMapEquiv, mul_inv_cancel_left]
      rw [hout, hinv _ ⟨_, (Quotient.out q).property, rfl⟩]
    rw [← map_probHaar E]
    exact ((E.toHomeomorph.measurableEmbedding).integral_map _).trans
      (integral_congr_ae (Filter.Eventually.of_forall hval))
  · have h1 : probHaar (d'.TorusQuot T) = 0 := by simp [probHaar, hcpt]
    have h2 : probHaar (d.TorusQuot T₂) = 0 := by
      have : ¬ CompactSpace (d.TorusQuot T₂) := fun h =>
        hcpt ((compactSpace_torusQuot_map_iff j T).1 h)
      simp [probHaar, this]
    rw [h1, h2, integral_zero_measure, integral_zero_measure]

/-- `μ(T_{t₀})` is the torus of `μ t₀`, as an element of `𝒯`. -/
theorem gammaClassMap_mk_torusOf {t₀ : ↥(GSpin d'.QW)} (ht₀ : d'.IsGammaElt t₀) :
    gammaClassMap j (Quot.mk _ ⟨d'.torusOf t₀, t₀, ht₀, rfl⟩) =
      Quot.mk _ ⟨d.torusOf (GSpin.map j d'.nondeg t₀), GSpin.map j d'.nondeg t₀,
        (isGammaElt_map_iff j t₀).2 ht₀, rfl⟩ :=
  congrArg (Quot.mk _) (Subtype.ext (torusOf_map j t₀).symm)

/-- The class of `Γ(G,H)` of an element `y` of `Γ(G̃,H̃)` maps to the class of `μ y`. -/
theorem gammaClassMap_eq_of_torusOf_eq {y : ↥(GSpin d'.QW)} (hy : d'.IsGammaElt y)
    {c : GammaClass d'} (hc : d'.torusOf y = (Quot.out c).val) :
    gammaClassMap j c = Quot.mk _ ⟨d.torusOf (GSpin.map j d'.nondeg y), GSpin.map j d'.nondeg y,
        (isGammaElt_map_iff j y).2 hy, rfl⟩ := by
  have : c = Quot.mk _ ⟨d'.torusOf y, y, hy, rfl⟩ := by
    conv_lhs => rw [← Quot.out_eq (c : Quot d'.TorusConj)]
    exact congrArg (Quot.mk _) (Subtype.ext hc.symm)
  rw [this, gammaClassMap_mk_torusOf j hy]

/-- Two elements of `Γ(G,H)` conjugate under `GSpin(W)(F)` have the same torus class. -/
theorem mk_torusOf_conj {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) (g : ↥(GSpin d.QW)) :
    (Quot.mk d.TorusConj ⟨d.torusOf (g * x * g⁻¹), g * x * g⁻¹, d.isGammaElt_conj hx g, rfl⟩ :
      GammaClass d) = Quot.mk _ ⟨d.torusOf x, x, hx, rfl⟩ :=
  (Quot.sound ⟨g, (torusOf_conj x g)⟩).symm

/-- **The orbit count for the torus-class map** (the group-theoretic part of Waldspurger,
arXiv 0904.0314, §7.2, (8)): for `t₀ ∈ Γ(G̃,H̃)`, the elements `y ∈ Γ(G̃,H̃)` with `μ y`
`GSpin(W)(F)`-conjugate to `μ t₀` form
`|W(c₀)| · Σ_{c ∈ φ⁻¹(c₀)} |W(c)|⁻¹` classes under `GSpin(W̃)(F)`-conjugacy, `c₀ = φ[T_{t₀}]`.
(Over each class `c` of the fibre there are `|W(c₀)|` such elements with torus `T_c`, permuted
freely by `W(c)`.) -/
theorem card_conjOn_eq_sum_fibre {t₀ : ↥(GSpin d'.QW)} (ht₀ : d'.IsGammaElt t₀) :
    (Nat.card (Quot (ConjOn (d := d')
        {y | d'.IsGammaElt y ∧ ∃ g : ↥(GSpin d.QW),
          GSpin.map j d'.nondeg y = g * GSpin.map j d'.nondeg t₀ * g⁻¹})) : ℚ) =
      ∑' c : {c : GammaClass d' // gammaClassMap j c = gammaClassMap j
          (Quot.mk _ ⟨d'.torusOf t₀, t₀, ht₀, rfl⟩)},
        (weylCard d (gammaClassMap j c.val) : ℚ) / weylCard d' c.val := by
  classical
  set μ := GSpin.map j d'.nondeg with hμ
  have hinj : Function.Injective μ := GSpin.map_injective j d'.nondeg
  set c₀ := gammaClassMap j (Quot.mk _ ⟨d'.torusOf t₀, t₀, ht₀, rfl⟩) with hc₀
  set Y : Set ↥(GSpin d'.QW) :=
    {y | d'.IsGammaElt y ∧ ∃ g : ↥(GSpin d.QW), μ y = g * μ t₀ * g⁻¹} with hY
  set Yd : Set ↥(GSpin d.QW) :=
    {t | d.IsGammaElt t ∧ ∃ g : ↥(GSpin d.QW), t = g * μ t₀ * g⁻¹} with hYd
  have hμt₀ : d.IsGammaElt (μ t₀) := (isGammaElt_map_iff j t₀).2 ht₀
  have hYΓ : ∀ y ∈ Y, d'.IsGammaElt y := fun y hy => hy.1
  have hYc : ∀ y ∈ Y, ∀ g : ↥(GSpin d'.QW), d'.IsGammaElt (g * y * g⁻¹) → g * y * g⁻¹ ∈ Y := by
    rintro y ⟨-, h, hh⟩ g hg
    exact ⟨hg, μ g * h, by rw [map_mul, map_mul, map_inv, hh]; group⟩
  have hYdΓ : ∀ y ∈ Yd, d.IsGammaElt y := fun y hy => hy.1
  have hYdc : ∀ y ∈ Yd, ∀ g : ↥(GSpin d.QW), d.IsGammaElt (g * y * g⁻¹) → g * y * g⁻¹ ∈ Yd := by
    rintro y ⟨-, h, rfl⟩ g hg
    exact ⟨hg, g * h, by group⟩
  -- the fibre of `Yd` over `c₀`: finite, of cardinality `|W(c₀)|`
  have hfinYd : (fibOn Yd c₀).Finite := by
    rcases (fibOn Yd c₀).eq_empty_or_nonempty with h | ⟨x, hxY, hxT⟩
    · rw [h]; exact Set.finite_empty
    refine (finite_conj_torusOf (hYdΓ x hxY)).subset fun t ⟨htY, htT⟩ => ⟨?_, ?_⟩
    · rw [hxT, ← htT]; exact d.self_mem_torusOf t
    · obtain ⟨-, a, rfl⟩ := hxY
      obtain ⟨-, b, rfl⟩ := htY
      refine ⟨bcGSpin d.QW (b * a⁻¹), ?_⟩
      simp only [map_mul, map_inv]; group
  have hcardYd : Nat.card (fibOn Yd c₀) = weylCard d c₀ := by
    have h := card_classOn_mul_weylCard hYdΓ hYdc c₀ hfinYd
    have hone : Nat.card {q : Quot (ConjOn Yd) // classOn hYdΓ q = c₀} = 1 := by
      have hmem : μ t₀ ∈ Yd := ⟨hμt₀, 1, by group⟩
      refine Nat.card_eq_one_iff_exists.2 ⟨⟨Quot.mk _ ⟨_, hmem⟩, ?_⟩, ?_⟩
      · change Quot.mk _ _ = c₀
        rw [hc₀, gammaClassMap_mk_torusOf j ht₀]
      · rintro ⟨q, -⟩
        induction q using Quot.ind with
        | mk y =>
        obtain ⟨-, a, ha⟩ := y.property
        exact Subtype.ext (Quot.sound ⟨a⁻¹, by rw [ha]; group⟩)
    rw [hone, one_mul] at h
    exact h.symm
  -- the fibres of `Y` over the classes of the fibre of `φ`
  have hequiv : ∀ c : GammaClass d', gammaClassMap j c = c₀ →
      Nonempty (fibOn Y c ≃ fibOn Yd c₀) := by
    intro c hc
    obtain ⟨g, hg⟩ := exists_conj_out_gammaClassMap j c
    rw [hc] at hg
    have hto : ∀ y ∈ fibOn Y c, g * μ y * g⁻¹ ∈ fibOn Yd c₀ := by
      rintro y ⟨⟨hyΓ, h, hh⟩, hyT⟩
      refine ⟨⟨d.isGammaElt_conj ((isGammaElt_map_iff j y).2 hyΓ) g, g * h, by
        rw [hh]; group⟩, ?_⟩
      rw [torusOf_conj, torusOf_map, hyT, hg]
    have hfrom : ∀ t ∈ fibOn Yd c₀, ∃ y ∈ fibOn Y c, g * μ y * g⁻¹ = t := by
      rintro t ⟨⟨htΓ, h, rfl⟩, htT⟩
      have hmem := d.self_mem_torusOf (h * μ t₀ * h⁻¹)
      rw [htT, hg] at hmem
      obtain ⟨_, ⟨y, hyc, rfl⟩, hy⟩ := hmem
      have hy' : μ y = g⁻¹ * (h * μ t₀ * h⁻¹) * g := by
        rw [← hy]; simp [MulAut.conj_apply]; group; rfl
      have hyΓ : d'.IsGammaElt y := by
        rw [← isGammaElt_map_iff j]
        change d.IsGammaElt (μ y)
        rw [hy']
        simpa using d.isGammaElt_conj htΓ g⁻¹
      refine ⟨y, ⟨⟨hyΓ, g⁻¹ * h, by rw [hy']; group⟩, ?_⟩, by rw [hy']; group⟩
      apply Subgroup.map_injective hinj
      rw [← torusOf_map, show GSpin.map j d'.nondeg y = μ y from rfl, hy',
        show g⁻¹ * (h * μ t₀ * h⁻¹) * g = g⁻¹ * (h * μ t₀ * h⁻¹) * g⁻¹⁻¹ by group,
        torusOf_conj, htT, hg, Subgroup.map_map]
      rw [show ((MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom) =
        MonoidHom.id _ from MonoidHom.ext fun x => by
          change g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x; group]
      exact Subgroup.map_id _
    refine ⟨Equiv.ofBijective (fun y => ⟨_, hto y.val y.property⟩) ⟨fun a b hab => ?_, fun t => ?_⟩⟩
    · apply Subtype.ext
      apply hinj
      have := congrArg Subtype.val hab
      simpa using this
    · obtain ⟨y, hy, hyt⟩ := hfrom t.val t.property
      exact ⟨⟨y, hy⟩, Subtype.ext hyt⟩
  have hempty : ∀ c : GammaClass d', gammaClassMap j c ≠ c₀ → fibOn Y c = ∅ := by
    intro c hc
    refine Set.eq_empty_of_forall_notMem fun y ⟨⟨hyΓ, h, hh⟩, hyT⟩ => hc ?_
    rw [gammaClassMap_eq_of_torusOf_eq j hyΓ hyT, hc₀, gammaClassMap_mk_torusOf j ht₀]
    have := mk_torusOf_conj hμt₀ h
    simp only [← hh] at this
    exact this
  have hfin : ∀ c, (fibOn Y c).Finite := by
    intro c
    by_cases hc : gammaClassMap j c = c₀
    · obtain ⟨e⟩ := hequiv c hc
      have := hfinYd.to_subtype
      have : Finite (fibOn Y c) := Finite.of_equiv _ e.symm
      exact Set.toFinite _
    · rw [hempty c hc]; exact Set.finite_empty
  rw [card_quot_conjOn hYΓ hYc hfin]
  have := finite_gammaClass d'
  let _ : Fintype (GammaClass d') := Fintype.ofFinite _
  rw [tsum_fintype, tsum_fintype]
  have hterm : ∀ b : GammaClass d', (Nat.card (fibOn Y b) : ℚ) / weylCard d' b =
      if gammaClassMap j b = c₀ then (weylCard d c₀ : ℚ) / weylCard d' b else 0 := by
    intro b
    split_ifs with hb
    · obtain ⟨e⟩ := hequiv b hb
      rw [Nat.card_congr e, hcardYd]
    · rw [hempty b hb]; simp
  rw [Finset.sum_congr rfl fun b _ => hterm b, ← Finset.sum_filter,
    Finset.sum_subtype (Finset.univ.filter fun b => gammaClassMap j b = c₀)
      (p := fun b => gammaClassMap j b = c₀) (by simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [b.property]

/-- `|W(T)|` is invariant under conjugating `T`
(`Subgroup.relIndex_centralizer_normalizer_map_equiv`). -/
theorem weylCardOf_map_conj (T : Subgroup ↥(GSpin d.QW)) (g : ↥(GSpin d.QW)) :
    weylCardOf d (T.map (MulAut.conj g).toMonoidHom) = weylCardOf d T :=
  Subgroup.relIndex_centralizer_normalizer_map_equiv T (MulAut.conj g)

/-- `|W(φ c)| = |W(μ(T_c))|`: the Weyl group of the image class is computed on `μ` of the
representative torus. -/
theorem weylCard_gammaClassMap (c : GammaClass d') :
    weylCard d (gammaClassMap j c) =
      weylCardOf d ((Quot.out c).val.map (GSpin.map j d'.nondeg)) := by
  obtain ⟨g, hg⟩ := exists_conj_out_gammaClassMap j c
  rw [weylCard, hg, weylCardOf_map_conj]

end GGPData

end GSpinGGP
