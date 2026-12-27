/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ParIndClass
import GSpinGGP.GGP.LeviGammaClasses

/-!
# Counting a factor of `X^M((t, t))` by the class map

For an isometric embedding `j : W̃ → W` of the first spaces of two GGP data, the number of
`GSpin(W̃)`-classes of elements `a` with `C(j) a` conjugate to `C(j) t₀` (`t₀ ∈ Γ(G̃,H̃)`) is the
orbit count `Σ_{c ∈ φ⁻¹(φ[T_{t₀}])} |W(φ c)| / |W(c)|` of `card_conjOn_eq_sum_fibre`, with
`φ = gammaClassMap j`: such an `a` is automatically in `Γ(G̃,H̃)` (`isGammaElt_map_iff`).  This is
the count of the factor of `X^M((t, t))` on the weight-zero space `W̃` (used in the proof of Thesis
Lemma 7.3.1; for special orthogonal groups, Waldspurger, arXiv 0904.0314, §7.2, (8)–(9),
pp. 121–123).

## Main results

* `GGPData.quotGammaConjPreimageEquiv`: identifies `Quot (ConjOn (gammaConjPreimage j t))` with
  the conjugacy classes of `GSpin(W̃)(F)` mapping into the class of `t`.
* `GGPData.ncard_conjClasses_map_eq_sum_fibre`.
* `GGPData.relConjClasses_diag_conj`: `X^M((t, t))` only depends on the class of `t`.
* `GGPData.IsLeviEmbedding.exists_flagLeviDatum_ncard_relConjClasses`: the count of `X^M((t, t))`
  for the flag Levi datum of a Levi embedding.
-/

noncomputable section

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {d d' : GGPData F} (j : d'.QW →qᵢ d.QW)

/-- **The index set of `HasInducedGammaIntegrand` as a set of conjugacy classes of
`GSpin(W̃)(F)`**: identifies `Quot (ConjOn (gammaConjPreimage j t))` with the conjugacy classes
`α` of `GSpin(W̃)(F)` whose image under `GSpin.map j` is conjugate to `t` in `GSpin(W)(F)`. -/
noncomputable def quotGammaConjPreimageEquiv {t : ↥(GSpin d.QW)} (ht : d.IsGammaElt t) :
    Quot (ConjOn (d := d') (gammaConjPreimage j t)) ≃
      {α : ConjClasses (GSpin d'.QW) | ∃ a, ConjClasses.mk a = α ∧
        ∃ g, GSpin.map j d'.nondeg a = g * t * g⁻¹} :=
  Equiv.ofBijective (Quot.lift (fun y => ⟨ConjClasses.mk y.val, y.val, rfl, y.property.right⟩)
    fun _ _ ⟨g, hg⟩ =>
      Subtype.ext (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨g, hg.symm⟩))) <| by
    refine ⟨fun p q hpq => ?_, fun ⟨α, a, hα, g, hg⟩ => ?_⟩
    · induction p using Quot.ind with | mk a => ?_
      induction q using Quot.ind with | mk b => ?_
      obtain ⟨k, hk⟩ :=
        isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 (congrArg Subtype.val hpq))
      exact Quot.sound ⟨k, hk.symm⟩
    · have hΓ : d'.IsGammaElt a := by
        rw [← isGammaElt_map_iff j, hg]
        exact isGammaElt_conj d ht g
      exact ⟨Quot.mk _ ⟨a, hΓ, g, hg⟩, Subtype.ext hα⟩

/-- **The classes over `C(j) t₀`, counted by the class map** (used in the proof of Thesis
Lemma 7.3.1): the number of `GSpin(W̃)`-classes of `a` with `C(j) a ~ C(j) t₀` in `GSpin(W)` is
`Σ_{c ∈ φ⁻¹(φ[T_{t₀}])} |W(φ c)| / |W(c)|` (`card_conjOn_eq_sum_fibre`; every such `a` lies in
`Γ(G̃,H̃)` by `isGammaElt_map_iff` and `isGammaElt_conj`, so the classes are those counted
there). -/
theorem ncard_conjClasses_map_eq_sum_fibre {t₀ : ↥(GSpin d'.QW)} (ht₀ : d'.IsGammaElt t₀) :
    (({α : ConjClasses (GSpin d'.QW) | ∃ a, ConjClasses.mk a = α ∧
        ∃ g, GSpin.map j d'.nondeg a = g * GSpin.map j d'.nondeg t₀ * g⁻¹}.ncard : ℕ) : ℚ) =
      ∑' c : {c : GammaClass d' // gammaClassMap j c = gammaClassMap j
          (Quot.mk _ ⟨d'.torusOf t₀, t₀, ht₀, rfl⟩)},
        (weylCard d (gammaClassMap j c.val) : ℚ) / weylCard d' c.val := by
  rw [← card_conjOn_eq_sum_fibre j ht₀, ← Nat.card_coe_set_eq,
    ← Nat.card_congr (quotGammaConjPreimageEquiv j ((isGammaElt_map_iff j t₀).2 ht₀))]

/-- **`X^M((t, t))` only depends on the class of `t`** (`relConjClasses_conj`, with the conjugator
`diag g`). -/
theorem relConjClasses_diag_conj (H : Subgroup d.ambientˣ) (t g : ↥(GSpin d.QW)) :
    relConjClasses H d.G ((d.diag (g * t * g⁻¹) : ↥d.G) : d.ambientˣ) =
      relConjClasses H d.G ((d.diag t : ↥d.G) : d.ambientˣ) := by
  rw [map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  exact relConjClasses_conj (d.diag g).property

/-- **The count of `X^M((t, t))` for a Levi embedding** (used in the proof of Thesis Lemma 7.3.1;
for special orthogonal groups, Waldspurger, arXiv 0904.0314, §7.2, (8)–(9), pp. 121–123).  For a
Levi embedding `ι : G̃(F) → P/U` of a flag pair `(F_W, F_V)` there are a flag Levi datum `L` of that
flag pair, an isometric embedding `j : W̃ → W` and `v ∈ GSpin(V)` with:
* the weight-zero spaces of `L` are the images of embeddings `jW`, `jV` through which `ι` is given
  as in `IsLeviEmbedding` (`ι g` is the class of `(C(jW) g₁, C(jV) g₂)`, or of
  `(C(jW) g₂, C(jV) g₁)` when the two factors are swapped), and `j = jW`, resp.
  `j = jW ∘ (W̃ ⊆ Ṽ)`;
* every `ι g` is the class of an element of `P` lying in `M`;
* `ι(diag' x)` is the class of some `p ∈ P ∩ M` with `(1, v) p (1, v)⁻¹ = diag (C(j) x)`
  (as in `IsLeviEmbedding.exists_conj_diag`);
* if `t ∈ Γ(G,H)` and `X^M((t, t))` is nonempty, then `t` is conjugate to `C(j) t₀` for some
  `t₀ ∈ Γ(G̃,H̃)`, and `|X^M((t, t))|` is given by the formula below at `t₀`
  (`relConjClasses_diag_conj`);
* for `t₀ ∈ Γ(G̃,H̃)`, `|X^M((C(j) t₀, C(j) t₀))| = Σ_{c ∈ φ⁻¹(φ[T_{t₀}])} |W(φ c)| / |W(c)|`
  with `φ = gammaClassMap j` (`ncard_relConjClasses_diag`; the factor on the larger of the two
  weight-zero spaces is a single class, `subsingleton_snd_of_finrank_lt`,
  `subsingleton_fst_of_finrank_lt`, and the other is `ncard_conjClasses_map_eq_sum_fibre`).

Taken alone, a factor may have several classes: for `dim W = 3`, `dim V = 4`, a line in each flag
and `t` moving a plane `W''_t ≅ X_V`, the factor on the plane `X_V` has two classes (and the one
on the line `X_W` is empty), and for a line flag in `V` alone with `X_V ≅ W''_t`, the factor on
the smaller space `X_V` has two classes, so `|X^M((t, t))| = 2`. -/
theorem IsLeviEmbedding.exists_flagLeviDatum_ncard_relConjClasses {FW : IsotropicFlag d.QW}
    {FV : IsotropicFlag d.QV} {ι : ↥d'.G →* d.LeviQuot FW FV} (h : d.IsLeviEmbedding FW FV d' ι) :
    ∃ (L : d.FlagLeviDatum) (j : d'.QW →qᵢ d.QW) (v : ↥(GSpin d.QV)), L.FW = FW ∧ L.FV = FV ∧
      ((∃ (jW : d'.QW →qᵢ d.QW) (jV : d'.QV →qᵢ d.QV), j = jW ∧
          wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap ∧
          wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap ∧
          ∀ g : ↥d'.G, ∃ p : ↥(d.whittB FW FV), (p : ↥d.G) =
            d.pair (GSpin.map jW d'.nondeg (d'.fst g), GSpin.map jV d'.nondeg_QV (d'.snd g)) ∧
            ι g = QuotientGroup.mk p) ∨
        (∃ (jW : d'.QV →qᵢ d.QW) (jV : d'.QW →qᵢ d.QV),
          j = jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ) ∧
          wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap ∧
          wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap ∧
          ∀ g : ↥d'.G, ∃ p : ↥(d.whittB FW FV), (p : ↥d.G) =
            d.pair (GSpin.map jW d'.nondeg_QV (d'.snd g), GSpin.map jV d'.nondeg (d'.fst g)) ∧
            ι g = QuotientGroup.mk p)) ∧
      (∀ g : ↥d'.G, ∃ p : ↥(d.whittB FW FV), (p : ↥d.G) ∈ L.M ∧ ι g = QuotientGroup.mk p) ∧
      (∀ x : ↥(GSpin d'.QW), ∃ p : ↥(d.whittB FW FV), (p : ↥d.G) ∈ L.M ∧
        ι (d'.diag x) = QuotientGroup.mk p ∧
        d.inr v * (p : ↥d.G) * (d.inr v)⁻¹ = d.diag (GSpin.map j d'.nondeg x)) ∧
      (∀ t : ↥(GSpin d.QW), d.IsGammaElt t →
        (relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ)).Nonempty →
        ∃ (t₀ : ↥(GSpin d'.QW)) (ht₀ : d'.IsGammaElt t₀),
          (∃ g, t = g * GSpin.map j d'.nondeg t₀ * g⁻¹) ∧
          ((relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ)).ncard : ℚ) =
            ∑' c : {c : GammaClass d' // gammaClassMap j c = gammaClassMap j
                (Quot.mk _ ⟨d'.torusOf t₀, t₀, ht₀, rfl⟩)},
              (weylCard d (gammaClassMap j c.val) : ℚ) / weylCard d' c.val) ∧
      ∀ (t₀ : ↥(GSpin d'.QW)) (ht₀ : d'.IsGammaElt t₀),
        ((relConjClasses L.Mamb d.G
            ((d.diag (GSpin.map j d'.nondeg t₀) : ↥d.G) : d.ambientˣ)).ncard : ℚ) =
          ∑' c : {c : GammaClass d' // gammaClassMap j c = gammaClassMap j
              (Quot.mk _ ⟨d'.torusOf t₀, t₀, ht₀, rfl⟩)},
            (weylCard d (gammaClassMap j c.val) : ℚ) / weylCard d' c.val := by
  -- combining the conjugacy to `C(j) t₀` with the count at `t₀`
  have hcomb : ∀ (L : d.FlagLeviDatum) (j : d'.QW →qᵢ d.QW),
      (∀ t : ↥(GSpin d.QW), d.IsGammaElt t →
        (relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ)).Nonempty →
        ∃ t₀ : ↥(GSpin d'.QW), d'.IsGammaElt t₀ ∧
          ∃ g, t = g * GSpin.map j d'.nondeg t₀ * g⁻¹) →
      (∀ (t₀ : ↥(GSpin d'.QW)) (ht₀ : d'.IsGammaElt t₀),
        ((relConjClasses L.Mamb d.G
            ((d.diag (GSpin.map j d'.nondeg t₀) : ↥d.G) : d.ambientˣ)).ncard : ℚ) =
          ∑' c : {c : GammaClass d' // gammaClassMap j c = gammaClassMap j
              (Quot.mk _ ⟨d'.torusOf t₀, t₀, ht₀, rfl⟩)},
            (weylCard d (gammaClassMap j c.val) : ℚ) / weylCard d' c.val) →
      ∀ t : ↥(GSpin d.QW), d.IsGammaElt t →
        (relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ)).Nonempty →
        ∃ (t₀ : ↥(GSpin d'.QW)) (ht₀ : d'.IsGammaElt t₀),
          (∃ g, t = g * GSpin.map j d'.nondeg t₀ * g⁻¹) ∧
          ((relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ)).ncard : ℚ) =
            ∑' c : {c : GammaClass d' // gammaClassMap j c = gammaClassMap j
                (Quot.mk _ ⟨d'.torusOf t₀, t₀, ht₀, rfl⟩)},
              (weylCard d (gammaClassMap j c.val) : ℚ) / weylCard d' c.val := by
    intro L j hG1 hcount t ht hne
    obtain ⟨t₀, ht₀, g, hg⟩ := hG1 t ht hne
    refine ⟨t₀, ht₀, ⟨g, hg⟩, ?_⟩
    subst hg
    rw [relConjClasses_diag_conj]
    exact hcount t₀ ht₀
  have hconj : ∀ (v : ↥(GSpin d.QV)) (y : ↥(GSpin d.QW)) (z : ↥(GSpin d.QV)),
      d.inr v * d.pair (y, z) * (d.inr v)⁻¹ = d.pair (y, v * z * v⁻¹) := fun v y z => by
    simp only [inr, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.inr_apply, ← map_mul,
      ← map_inv, Prod.mk_mul_mk, Prod.inv_mk, one_mul, inv_one, mul_one]
  have hdiag : ∀ y : ↥(GSpin d.QW), d.diag y = d.pair (y, d.incl y) := fun _ => rfl
  have hinc : ∀ {e : GGPData F} (y : ↥(GSpin e.QW)),
      e.incl y = GSpin.map (QuadraticMap.Isometry.inl e.QW e.QZ) e.nondeg y := fun _ => rfl
  -- a class set with a member and at most one element has one element
  have hone : ∀ {G : Type} [Group G] {s : Set (ConjClasses G)}, s.Subsingleton → ∀ a : G,
      ConjClasses.mk a ∈ s → s.ncard = 1 := fun hs a ha =>
    Set.ncard_eq_one.2 ⟨_, hs.eq_singleton_of_mem ha⟩
  have hdV : ∀ e : GGPData F, Module.finrank F e.V = e.m + (2 * e.r + 1) := fun e => by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  rcases h with ⟨jW, jV, hjW, hjV, hW, hV, hι⟩ | ⟨jW, jV, hjW, hjV, hW, hV, hι⟩
  · obtain ⟨ιW, _, _, bW, wtW, hsW, hW0⟩ := exists_flagSplitting_wtSpan_zero_range d.nondeg
      d'.nondeg FW jW hjW (by simp only [Module.finrank_fin_fun]; omega)
    obtain ⟨ιV, _, _, bV, wtV, hsV, hV0⟩ := exists_flagSplitting_wtSpan_zero_range d.nondeg_QV
      d'.nondeg_QV FV jV hjV (by rw [hdV, hdV]; omega)
    let L : d.FlagLeviDatum := ⟨FW, FV, ιW, ιV, bW, wtW, bV, wtV, hsW, hsV⟩
    have hM : ∀ a b, d.pair (GSpin.map jW d'.nondeg a, GSpin.map jV d'.nondeg_QV b) ∈ L.M :=
      fun a b => ⟨GSpin.map_mem_flagLevi jW d'.nondeg bW wtW hsW.orth hW0 a,
        GSpin.map_mem_flagLevi jV d'.nondeg_QV bV wtV hsV.orth hV0 b⟩
    obtain ⟨v, hv⟩ := exists_conj_map_eq_map d'.nondeg d.nondeg_QV
      (jV.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ))
      ((QuadraticMap.Isometry.inl d.QW d.QZ).comp jW) (by rw [hdV, Module.finrank_fin_fun]; omega)
    -- `C(jV) (incl' y) ~ incl (C(jW) y)`
    have hv' : ∀ y, v * GSpin.map jV d'.nondeg_QV (d'.incl y) * v⁻¹ =
        d.incl (GSpin.map jW d'.nondeg y) := fun y => by
      rw [hinc, hinc, ← GSpin.map_comp, ← GSpin.map_comp, hv]
    have hG1 : ∀ t : ↥(GSpin d.QW), d.IsGammaElt t →
        (relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ)).Nonempty →
        ∃ t₀ : ↥(GSpin d'.QW), d'.IsGammaElt t₀ ∧
          ∃ g, t = g * GSpin.map jW d'.nondeg t₀ * g⁻¹ := fun t ht ⟨c, hc⟩ => by
      obtain ⟨a, -, -, ⟨g, hg⟩, -, -⟩ :=
        (L.mem_relConjClasses_diag_iff d'.nondeg d'.nondeg_QV jW jV hW0 hV0 ht c).1 hc
      refine ⟨a, ?_, g⁻¹, by rw [hg]; group⟩
      rw [← isGammaElt_map_iff jW, hg]
      exact isGammaElt_conj d ht g
    have hcount : ∀ (t₀ : ↥(GSpin d'.QW)) (ht₀ : d'.IsGammaElt t₀),
        ((relConjClasses L.Mamb d.G
            ((d.diag (GSpin.map jW d'.nondeg t₀) : ↥d.G) : d.ambientˣ)).ncard : ℚ) =
          ∑' c : {c : GammaClass d' // gammaClassMap jW c = gammaClassMap jW
              (Quot.mk _ ⟨d'.torusOf t₀, t₀, ht₀, rfl⟩)},
            (weylCard d (gammaClassMap jW c.val) : ℚ) / weylCard d' c.val := fun t₀ ht₀ => by
      have htΓ := (isGammaElt_map_iff jW t₀).2 ht₀
      have hAW : ConjClasses.mk t₀ ∈ {α : ConjClasses (GSpin d'.QW) | ∃ a, ConjClasses.mk a = α ∧
          ∃ g, GSpin.map jW d'.nondeg a = g * GSpin.map jW d'.nondeg t₀ * g⁻¹} :=
        ⟨t₀, rfl, 1, by group⟩
      have hAV := hone (subsingleton_snd_of_finrank_lt d d'.nondeg d'.nondeg_QV jW jV htΓ
          (by rw [hdV, Module.finrank_fin_fun]; omega) ⟨_, hAW⟩)
        (d'.incl t₀) ⟨d'.incl t₀, rfl, v⁻¹, by rw [← hv' t₀]; group⟩
      rw [L.ncard_relConjClasses_diag d'.nondeg d'.nondeg_QV jW jV hW0 hV0 htΓ, hAV, mul_one]
      exact ncard_conjClasses_map_eq_sum_fibre jW ht₀
    refine ⟨L, jW, v, rfl, rfl, Or.inl ⟨jW, jV, rfl, hW0, hV0, hι⟩, fun g => ?_, fun x => ?_,
      hcomb L jW hG1 hcount, hcount⟩
    · obtain ⟨p, hp, hιp⟩ := hι g
      exact ⟨p, by rw [hp]; exact hM _ _, hιp⟩
    · obtain ⟨p, hp, hιp⟩ := hι (d'.diag x)
      refine ⟨p, by rw [hp]; exact hM _ _, hιp, ?_⟩
      rw [hp, hconj, hdiag]
      exact congrArg (fun z => d.pair (GSpin.map jW d'.nondeg x, z)) (hv' x)
  · obtain ⟨ιW, _, _, bW, wtW, hsW, hW0⟩ := exists_flagSplitting_wtSpan_zero_range d.nondeg
      d'.nondeg_QV FW jW hjW (by rw [hdV, Module.finrank_fin_fun]; omega)
    obtain ⟨ιV, _, _, bV, wtV, hsV, hV0⟩ := exists_flagSplitting_wtSpan_zero_range d.nondeg_QV
      d'.nondeg FV jV hjV (by rw [hdV, Module.finrank_fin_fun]; omega)
    let L : d.FlagLeviDatum := ⟨FW, FV, ιW, ιV, bW, wtW, bV, wtV, hsW, hsV⟩
    have hM : ∀ a b, d.pair (GSpin.map jW d'.nondeg_QV a, GSpin.map jV d'.nondeg b) ∈ L.M :=
      fun a b => ⟨GSpin.map_mem_flagLevi jW d'.nondeg_QV bW wtW hsW.orth hW0 a,
        GSpin.map_mem_flagLevi jV d'.nondeg bV wtV hsV.orth hV0 b⟩
    set j := jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ) with hjdef
    have hlt : Module.finrank F (Fin d'.m → F) < d.m := by rw [Module.finrank_fin_fun]; omega
    obtain ⟨v, hv⟩ := exists_conj_map_eq_map d'.nondeg d.nondeg_QV jV
      ((QuadraticMap.Isometry.inl d.QW d.QZ).comp j) (by rw [hdV, Module.finrank_fin_fun]; omega)
    -- `C(jW) (incl' y) = C(j) y`
    have hj : ∀ y, GSpin.map jW d'.nondeg_QV (d'.incl y) = GSpin.map j d'.nondeg y := fun y => by
      rw [hinc, ← GSpin.map_comp]
    have hG1 : ∀ t : ↥(GSpin d.QW), d.IsGammaElt t →
        (relConjClasses L.Mamb d.G ((d.diag t : ↥d.G) : d.ambientˣ)).Nonempty →
        ∃ t₀ : ↥(GSpin d'.QW), d'.IsGammaElt t₀ ∧
          ∃ g, t = g * GSpin.map j d'.nondeg t₀ * g⁻¹ := fun t ht ⟨c, hc⟩ => by
      obtain ⟨-, b, -, -, hb, -⟩ :=
        (L.mem_relConjClasses_diag_iff d'.nondeg_QV d'.nondeg jW jV hW0 hV0 ht c).1 hc
      obtain ⟨g, hg⟩ := (exists_conj_incl_iff d d'.nondeg jV j hlt b ht.1).1 hb
      refine ⟨b, ?_, g⁻¹, by rw [hg]; group⟩
      rw [← isGammaElt_map_iff j, hg]
      exact isGammaElt_conj d ht g
    have hcount : ∀ (t₀ : ↥(GSpin d'.QW)) (ht₀ : d'.IsGammaElt t₀),
        ((relConjClasses L.Mamb d.G
            ((d.diag (GSpin.map j d'.nondeg t₀) : ↥d.G) : d.ambientˣ)).ncard : ℚ) =
          ∑' c : {c : GammaClass d' // gammaClassMap j c = gammaClassMap j
              (Quot.mk _ ⟨d'.torusOf t₀, t₀, ht₀, rfl⟩)},
            (weylCard d (gammaClassMap j c.val) : ℚ) / weylCard d' c.val := fun t₀ ht₀ => by
      have htΓ := (isGammaElt_map_iff j t₀).2 ht₀
      have hBV : ∀ b : GSpin d'.QW, (∃ g, GSpin.map jV d'.nondeg b =
          g * d.incl (GSpin.map j d'.nondeg t₀) * g⁻¹) ↔
          ∃ g, GSpin.map j d'.nondeg b = g * GSpin.map j d'.nondeg t₀ * g⁻¹ := fun b =>
        exists_conj_incl_iff d d'.nondeg jV j hlt b htΓ.1
      have hAW := hone (subsingleton_fst_of_finrank_lt d d'.nondeg_QV d'.nondeg jW jV htΓ
          (by rw [hdV, Module.finrank_fin_fun]; omega)
          ⟨_, t₀, rfl, (hBV t₀).2 ⟨1, by group⟩⟩)
        (d'.incl t₀) ⟨d'.incl t₀, rfl, 1, by rw [hj]; group⟩
      rw [L.ncard_relConjClasses_diag d'.nondeg_QV d'.nondeg jW jV hW0 hV0 htΓ, hAW, one_mul,
        ← ncard_conjClasses_map_eq_sum_fibre j ht₀]
      congr 3
      ext β
      exact exists_congr fun b => and_congr_right fun _ => hBV b
    refine ⟨L, j, v, rfl, rfl, Or.inr ⟨jW, jV, rfl, hW0, hV0, hι⟩, fun g => ?_, fun x => ?_,
      hcomb L j hG1 hcount, hcount⟩
    · obtain ⟨p, hp, hιp⟩ := hι g
      exact ⟨p, by rw [hp]; exact hM _ _, hιp⟩
    · obtain ⟨p, hp, hιp⟩ := hι (d'.diag x)
      refine ⟨p, by rw [hp]; exact hM _ _, hιp, ?_⟩
      rw [hp, hconj, hdiag, hv]
      change d.pair (GSpin.map jW d'.nondeg_QV (d'.incl x), GSpin.map _ d'.nondeg x) = _
      rw [GSpin.map_comp _ j d'.nondeg d.nondeg, ← hj, ← hinc]

end GGPData

end GSpinGGP
