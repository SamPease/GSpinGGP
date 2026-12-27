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
groups Waldspurger, *Une formule intégrale reliée à la conjecture locale de Gross–Prasad,
2e partie*, arXiv 0904.0314, §7.2, Lemme, (5)–(8)).

* `exists_conj_out_gammaClassMap`: the representative torus of `φ[T]` is conjugate to `μ(T)`.
* `mem_range_gammaClassMap_iff`: a class of `Γ(G,H)` is in the image iff its torus is conjugate into
  `μ(GSpin(W̃))`.
* `torusIntegral_map_eq_integral`: the integral over `μ(T)(F)/A(F)` is an integral over `T(F)/A(F)`
  (probability Haar measures correspond).
* `gammaConjPreimage`, `torusFibreEquiv`, `fibOn_gammaConjPreimage_eq_empty`,
  `fibOn_gammaConjPreimage_equiv`, `finite_fibOn_gammaConjPreimage`: for generic `t ∈ T_c`,
  `fibOn (gammaConjPreimage j t) c'` is empty outside `φ⁻¹(c)` and in bijection with `W(T_c)`
  for `c' ∈ φ⁻¹(c)`.
* `card_conjOn_eq_sum_fibre`: the orbit count over a fibre of `φ`: the `y ∈ Γ(G̃,H̃)` with `μ y`
  conjugate to `μ t₀` form `|W(c₀)| Σ_{c ∈ φ⁻¹(c₀)} |W(c)|⁻¹` classes.
-/

open MeasureTheory

namespace GSpinGGP

namespace GGPData

section LocalFieldFibre

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {d d' : GGPData F} (j : d'.QW →qᵢ d.QW)

/-- The elements `y ∈ Γ(G̃,H̃)` whose image `μ y` is `GSpin(W)(F)`-conjugate to `t`. -/
abbrev gammaConjPreimage (t : ↥(GSpin d.QW)) : Set ↥(GSpin d'.QW) :=
  {y | d'.IsGammaElt y ∧ ∃ g : ↥(GSpin d.QW), GSpin.map j d'.nondeg y = g * t * g⁻¹}

/-- If `k` conjugates `μ(T')` onto `T` and `n ∈ N(T)`, then `k⁻¹ * n` conjugates `T` onto
`μ(T')`. -/
theorem map_conj_inv_mul_normalizer {T : Subgroup ↥(GSpin d.QW)} {T' : Subgroup ↥(GSpin d'.QW)}
    {k : ↥(GSpin d.QW)}
    (hk : T = (T'.map (GSpin.map j d'.nondeg)).map (MulAut.conj k).toMonoidHom)
    (n : ↥(Subgroup.normalizer (T : Set ↥(GSpin d.QW)))) :
    T.map (MulAut.conj (k⁻¹ * (n : ↥(GSpin d.QW)))).toMonoidHom =
      T'.map (GSpin.map j d'.nondeg) := by
  have hmul : (MulAut.conj (k⁻¹ * (n : ↥(GSpin d.QW)))).toMonoidHom =
      (MulAut.conj k⁻¹).toMonoidHom.comp (MulAut.conj (n : ↥(GSpin d.QW))).toMonoidHom := by
    ext x; simp [MulAut.conj_apply, mul_assoc]
  have hnT : T.map (MulAut.conj (n : ↥(GSpin d.QW))).toMonoidHom = T :=
    Subgroup.mem_normalizer_iff_map_conj_eq.1 n.property
  rw [hmul, ← Subgroup.map_map, hnT, hk]
  exact Subgroup.map_conj_inv_map_conj _ k

/-- For `g` conjugating `T` onto `μ(T')`, the continuous group isomorphism `T ≃ₜ* T'`
characterized by `μ (e t) = g * t * g⁻¹`. -/
noncomputable def torusFibreEquiv (T : Subgroup ↥(GSpin d.QW)) (T' : Subgroup ↥(GSpin d'.QW))
    (g : ↥(GSpin d.QW))
    (hg : T.map (MulAut.conj g).toMonoidHom = T'.map (GSpin.map j d'.nondeg)) :
    ↥T ≃ₜ* ↥T' :=
  let conjAut : ↥(GSpin d.QW) ≃ₜ* ↥(GSpin d.QW) :=
    { MulAut.conj g with
      continuous_toFun := by
        change Continuous fun t : ↥(GSpin d.QW) => g * t * g⁻¹
        fun_prop
      continuous_invFun := by
        change Continuous fun t : ↥(GSpin d.QW) => g⁻¹ * t * g⁻¹⁻¹
        fun_prop }
  (conjAut.ofSubgroups T (T'.map (GSpin.map j d'.nondeg)) hg).trans (torusMapEquiv j T').symm

/-- Characterizing equation of `torusFibreEquiv`: `μ (e t) = g * t * g⁻¹`. -/
theorem map_torusFibreEquiv (T : Subgroup ↥(GSpin d.QW)) (T' : Subgroup ↥(GSpin d'.QW))
    (g : ↥(GSpin d.QW))
    (hg : T.map (MulAut.conj g).toMonoidHom = T'.map (GSpin.map j d'.nondeg)) (t : ↥T) :
    GSpin.map j d'.nondeg (torusFibreEquiv j T T' g hg t : ↥(GSpin d'.QW)) =
      g * (t : ↥(GSpin d.QW)) * g⁻¹ := by
  rw [torusFibreEquiv, ContinuousMulEquiv.trans_apply, ← coe_torusMapEquiv,
    ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.coe_ofSubgroups_apply]
  rfl

/-- `torusFibreEquiv` carries the scalars of `T` onto the scalars of `T'`. -/
theorem scalarsIn_map_torusFibreEquiv (T : Subgroup ↥(GSpin d.QW)) (T' : Subgroup ↥(GSpin d'.QW))
    (g : ↥(GSpin d.QW))
    (hg : T.map (MulAut.conj g).toMonoidHom = T'.map (GSpin.map j d'.nondeg)) :
    (d.scalarsIn T).map (torusFibreEquiv j T T' g hg).toMulEquiv.toMonoidHom = d'.scalarsIn T' := by
  have hsc : ∀ c : Fˣ, g * scalarGSpin d.QW c * g⁻¹ = scalarGSpin d.QW c := fun c => by
    rw [(scalarGSpin_commute d.QW c g).eq.symm, mul_inv_cancel_right]
  ext t'
  simp only [Subgroup.mem_map, scalarsIn, Subgroup.mem_subgroupOf, MonoidHom.mem_range]
  constructor
  · rintro ⟨t, ⟨c, hc⟩, rfl⟩
    refine ⟨c, GSpin.map_injective j d'.nondeg ?_⟩
    change GSpin.map j d'.nondeg (scalarGSpin d'.QW c) =
      GSpin.map j d'.nondeg (torusFibreEquiv j T T' g hg t : ↥(GSpin d'.QW))
    rw [map_scalarGSpin, map_torusFibreEquiv, ← hc, hsc]
  · rintro ⟨c, hc⟩
    refine ⟨(torusFibreEquiv j T T' g hg).symm t', ⟨c, ?_⟩,
      (torusFibreEquiv j T T' g hg).apply_symm_apply t'⟩
    have h1 : GSpin.map j d'.nondeg (t' : ↥(GSpin d'.QW)) =
        g * ((torusFibreEquiv j T T' g hg).symm t' : ↥(GSpin d.QW)) * g⁻¹ := by
      have h2 := map_torusFibreEquiv j T T' g hg ((torusFibreEquiv j T T' g hg).symm t')
      rw [ContinuousMulEquiv.apply_symm_apply] at h2
      exact h2
    rw [← hc, map_scalarGSpin, ← hsc c] at h1
    exact mul_left_cancel (mul_right_cancel h1)

end LocalFieldFibre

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
        (GSpin.map j d'.nondeg (Quotient.out q : ↥T)) ∂(probHaar (d'.TorusQuot T)) :=
  (integral_torusQuot_comp_mulEquiv (torusMapEquiv j T) (scalarsIn_map_torusMapEquiv j T)
    (fun t a ha => by
      obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp ha
      rw [Subgroup.coe_mul, ← hc]
      exact hinv t t.property c)).symm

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

/-- `torusFibreEquiv` preserves and reflects the genericity condition `t ∈ T_♮`. -/
theorem gammaCond_torusFibreEquiv_iff {T : Subgroup ↥(GSpin d.QW)}
    {T' : Subgroup ↥(GSpin d'.QW)} {g : ↥(GSpin d.QW)}
    (hg : T.map (MulAut.conj g).toMonoidHom = T'.map (GSpin.map j d'.nondeg)) (t : ↥T) :
    (d'.IsGammaElt (torusFibreEquiv j T T' g hg t : ↥(GSpin d'.QW)) ∧
        d'.torusOf (torusFibreEquiv j T T' g hg t : ↥(GSpin d'.QW)) = T') ↔
      (d.IsGammaElt t ∧ d.torusOf t = T) := by
  rw [← gammaCond_map_iff j T', map_torusFibreEquiv, ← hg, torusOf_conj]
  refine and_congr ?_ ?_
  · exact ⟨fun h => by simpa [mul_assoc] using d.isGammaElt_conj h g⁻¹,
      fun h => d.isGammaElt_conj h g⟩
  · exact ⟨fun h => by
        have := congrArg (Subgroup.map (MulAut.conj g⁻¹).toMonoidHom) h
        rwa [Subgroup.map_conj_inv_map_conj, Subgroup.map_conj_inv_map_conj] at this,
      fun h => by rw [h]⟩

/-- For `t ∈ Γ(G,H)` with `T_t = T_c`, classes `c'` outside `φ⁻¹(c)` have empty fibre in
`gammaConjPreimage j t`. -/
theorem fibOn_gammaConjPreimage_eq_empty {c : GammaClass d} {t : ↥(GSpin d.QW)}
    (ht : d.IsGammaElt t) (htT : d.torusOf t = (Quot.out c).val)
    {c' : GammaClass d'} (hc' : gammaClassMap j c' ≠ c) :
    fibOn (gammaConjPreimage j t) c' = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun y ⟨⟨hyΓ, h, hh⟩, hyT⟩ => hc' ?_
  rw [gammaClassMap_eq_of_torusOf_eq j hyΓ hyT]
  have h1 := mk_torusOf_conj ht h
  simp only [← hh] at h1
  rw [h1]
  exact (congrArg (Quot.mk d.TorusConj) (Subtype.ext htT)).trans
    (Quot.out_eq (c : Quot d.TorusConj))

private noncomputable def fibOnGammaConjPreimageToFun {c : GammaClass d} {t : ↥(GSpin d.QW)}
    (ht : d.IsGammaElt t) (htT : d.torusOf t = (Quot.out c).val)
    {c' : GammaClass d'} {k : ↥(GSpin d.QW)}
    (hk : (Quot.out c).val =
      ((Quot.out c').val.map (GSpin.map j d'.nondeg)).map (MulAut.conj k).toMonoidHom)
    (w : d.WeylQuot (Quot.out c).val) : fibOn (gammaConjPreimage j t) c' :=
  let n := Quotient.out w
  let hg := map_conj_inv_mul_normalizer j hk n
  let y : ↥(Quot.out c').val :=
    torusFibreEquiv j (Quot.out c).val (Quot.out c').val
      (k⁻¹ * (n : ↥(GSpin d.QW))) hg ⟨t, htT ▸ d.self_mem_torusOf t⟩
  have hyCond : d'.IsGammaElt y ∧ d'.torusOf y = (Quot.out c').val :=
    (gammaCond_torusFibreEquiv_iff j hg ⟨t, htT ▸ d.self_mem_torusOf t⟩).2 ⟨ht, htT⟩
  ⟨y, ⟨⟨hyCond.1, k⁻¹ * (n : ↥(GSpin d.QW)),
      map_torusFibreEquiv j (Quot.out c).val (Quot.out c').val _ hg
        ⟨t, htT ▸ d.self_mem_torusOf t⟩⟩,
    hyCond.2⟩⟩

/-- **The fibre of `gammaConjPreimage j t` over a class `c' ∈ φ⁻¹(c)`** (extracted from the
orbit count of Waldspurger, arXiv:0904.0314, §7.2, (8)): for `t ∈ Γ(G,H)` with `T_t = T_c` and
`k` conjugating `μ(T_{c'})` onto `T_c`, the map
`w ↦ μ⁻¹(k⁻¹ (n_w t n_w⁻¹) k)` is a bijection `W(T_c) ≃ fibOn (gammaConjPreimage j t) c'`.
Unified in content (finite groups and conjugacy); `[PAdicField F]` is inherited from `fibOn`,
`commute_torusOf_of_commute`, and `torusOf_conj`. -/
noncomputable def fibOn_gammaConjPreimage_equiv {c : GammaClass d} {t : ↥(GSpin d.QW)}
    (ht : d.IsGammaElt t) (htT : d.torusOf t = (Quot.out c).val)
    {c' : GammaClass d'} {k : ↥(GSpin d.QW)}
    (hk : (Quot.out c).val =
      ((Quot.out c').val.map (GSpin.map j d'.nondeg)).map (MulAut.conj k).toMonoidHom) :
    d.WeylQuot (Quot.out c).val ≃ fibOn (gammaConjPreimage j t) c' :=
  Equiv.ofBijective (fibOnGammaConjPreimageToFun j ht htT hk) <| by
    set T := (Quot.out c).val
    have htmem : t ∈ T := htT ▸ d.self_mem_torusOf t
    refine ⟨fun w₁ w₂ h => ?_, fun ⟨y, ⟨hyΓ, h, hh⟩, hyT⟩ => ?_⟩
    · -- Injectivity: `N(T)` acts freely on `t` modulo `Z(T)` (`commute_torusOf_of_commute`).
      set n₁ := Quotient.out w₁
      set n₂ := Quotient.out w₂
      have hval : (fibOnGammaConjPreimageToFun j ht htT hk w₁ : ↥(GSpin d'.QW)) =
          (fibOnGammaConjPreimageToFun j ht htT hk w₂ : ↥(GSpin d'.QW)) :=
        congrArg Subtype.val h
      have hμ := congrArg (GSpin.map j d'.nondeg) hval
      simp only [fibOnGammaConjPreimageToFun, map_torusFibreEquiv] at hμ
      have hnt : (n₁ : ↥(GSpin d.QW)) * t * (n₁ : ↥(GSpin d.QW))⁻¹ =
          (n₂ : ↥(GSpin d.QW)) * t * (n₂ : ↥(GSpin d.QW))⁻¹ := by
        have h' := congrArg (fun x => k * x * k⁻¹) hμ
        simpa [mul_assoc] using h'
      have hcomm : Commute ((n₁ : ↥(GSpin d.QW))⁻¹ * n₂) t := by
        change _ * _ = _ * _
        calc ((n₁ : ↥(GSpin d.QW))⁻¹ * n₂) * t
            = (n₁ : ↥(GSpin d.QW))⁻¹ * ((n₂ : ↥(GSpin d.QW)) * t *
                (n₂ : ↥(GSpin d.QW))⁻¹) * n₂ := by group
          _ = t * ((n₁ : ↥(GSpin d.QW))⁻¹ * n₂) := by rw [← hnt]; group
      have hZ : n₁⁻¹ * n₂ ∈ (Subgroup.centralizer (T : Set ↥(GSpin d.QW))).subgroupOf
          (Subgroup.normalizer (T : Set ↥(GSpin d.QW))) := by
        rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
        intro s hs
        exact ((commute_torusOf_of_commute ht hcomm (htT ▸ hs)).eq).symm
      rw [← QuotientGroup.out_eq' w₁, ← QuotientGroup.out_eq' w₂]
      exact Quotient.sound (QuotientGroup.leftRel_apply.mpr hZ)
    · -- Surjectivity: `n = k * h` normalizes `T` and sends `t` to `k * μ y * k⁻¹`.
      have hn : k * h ∈ Subgroup.normalizer (T : Set ↥(GSpin d.QW)) := by
        rw [Subgroup.mem_normalizer_iff_map_conj_eq]
        change T.map (MulAut.conj (k * h)).toMonoidHom = T
        have hconj_eq : T.map (MulAut.conj (k * h)).toMonoidHom =
            d.torusOf (k * (h * t * h⁻¹) * k⁻¹) := by
          rw [← htT, ← torusOf_conj]
          congr 1; group
        rw [hconj_eq, ← hh, torusOf_conj, torusOf_map, hyT, ← hk]
      let n : ↥(Subgroup.normalizer (T : Set ↥(GSpin d.QW))) := ⟨k * h, hn⟩
      let w : d.WeylQuot T := QuotientGroup.mk n
      refine ⟨w, Subtype.ext (GSpin.map_injective j d'.nondeg ?_)⟩
      change GSpin.map j d'.nondeg (fibOnGammaConjPreimageToFun j ht htT hk w : ↥(GSpin d'.QW)) =
        GSpin.map j d'.nondeg y
      simp only [fibOnGammaConjPreimageToFun, map_torusFibreEquiv]
      obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul
        ((Subgroup.centralizer (T : Set ↥(GSpin d.QW))).subgroupOf
          (Subgroup.normalizer (T : Set ↥(GSpin d.QW)))) n
      have hzt : (z : ↥(GSpin d.QW)) * t = t * (z : ↥(GSpin d.QW)) :=
        (Subgroup.mem_centralizer_iff.mp (Subgroup.mem_subgroupOf.mp z.property) t htmem).symm
      set nw : ↥(Subgroup.normalizer (T : Set ↥(GSpin d.QW))) := Quotient.out w
      have hnt : (nw : ↥(GSpin d.QW)) * t * (nw : ↥(GSpin d.QW))⁻¹ =
          (n : ↥(GSpin d.QW)) * t * (n : ↥(GSpin d.QW))⁻¹ := by
        have hnw : nw = n * (z : ↥(Subgroup.normalizer (T : Set ↥(GSpin d.QW)))) := hz
        rw [hnw]
        simp only [Subgroup.coe_mul]
        calc (n : ↥(GSpin d.QW)) * (z : ↥(GSpin d.QW)) * t *
              ((z : ↥(GSpin d.QW))⁻¹ * (n : ↥(GSpin d.QW))⁻¹)
            = (n : ↥(GSpin d.QW)) * ((z : ↥(GSpin d.QW)) * t) *
              (z : ↥(GSpin d.QW))⁻¹ * (n : ↥(GSpin d.QW))⁻¹ := by group
          _ = (n : ↥(GSpin d.QW)) * (t * (z : ↥(GSpin d.QW))) *
              (z : ↥(GSpin d.QW))⁻¹ * (n : ↥(GSpin d.QW))⁻¹ := by rw [hzt]
          _ = (n : ↥(GSpin d.QW)) * t * (n : ↥(GSpin d.QW))⁻¹ := by group
      calc (k⁻¹ * (nw : ↥(GSpin d.QW))) * t * (k⁻¹ * (nw : ↥(GSpin d.QW)))⁻¹
          = k⁻¹ * ((nw : ↥(GSpin d.QW)) * t * (nw : ↥(GSpin d.QW))⁻¹) * k := by group
        _ = k⁻¹ * ((k * h) * t * (k * h)⁻¹) * k := by rw [hnt]
        _ = h * t * h⁻¹ := by group
        _ = GSpin.map j d'.nondeg y := hh.symm

/-- Explicit value of `fibOn_gammaConjPreimage_equiv` in terms of `torusFibreEquiv`. -/
theorem fibOn_gammaConjPreimage_equiv_apply {c : GammaClass d} {t : ↥(GSpin d.QW)}
    (ht : d.IsGammaElt t) (htT : d.torusOf t = (Quot.out c).val)
    {c' : GammaClass d'} {k : ↥(GSpin d.QW)}
    (hk : (Quot.out c).val =
      ((Quot.out c').val.map (GSpin.map j d'.nondeg)).map (MulAut.conj k).toMonoidHom)
    (w : d.WeylQuot (Quot.out c).val) :
    (fibOn_gammaConjPreimage_equiv j ht htT hk w : ↥(GSpin d'.QW)) =
      torusFibreEquiv j (Quot.out c).val (Quot.out c').val
        (k⁻¹ * (Quotient.out w).val)
        (map_conj_inv_mul_normalizer j hk (Quotient.out w))
        ⟨t, htT ▸ d.self_mem_torusOf t⟩ :=
  rfl

/-- Each fibre `fibOn (gammaConjPreimage j t) c'` is finite for `t ∈ T_{c,♮}`. -/
theorem finite_fibOn_gammaConjPreimage {c : GammaClass d} {t : ↥(GSpin d.QW)}
    (ht : d.IsGammaElt t) (htT : d.torusOf t = (Quot.out c).val) (c' : GammaClass d') :
    (fibOn (gammaConjPreimage j t) c').Finite := by
  by_cases hc' : gammaClassMap j c' = c
  · obtain ⟨k, hk⟩ := exists_conj_out_gammaClassMap j c'
    rw [hc'] at hk
    have : Finite (d.WeylQuot (Quot.out c).val) := by
      have := finite_weylQuot ht
      rwa [htT] at this
    have : Finite (fibOn (gammaConjPreimage j t) c') :=
      Finite.of_equiv _ (fibOn_gammaConjPreimage_equiv j ht htT hk)
    exact Set.toFinite _
  · rw [fibOn_gammaConjPreimage_eq_empty j ht htT hc']
    exact Set.finite_empty

/-- For any `t ∈ Γ(G,H)`, the rational classes of `gammaConjPreimage j t` are finite. -/
theorem finite_quot_conjOn_gammaConjPreimage {t : ↥(GSpin d.QW)} (ht : d.IsGammaElt t) :
    Finite (Quot (ConjOn (d := d') (gammaConjPreimage j t))) := by
  obtain ⟨g₀, ht₀, ht₀T⟩ := exists_conj_torusOf_eq_out ht rfl
  have hYeq : gammaConjPreimage j t = gammaConjPreimage j (g₀ * t * g₀⁻¹) := by
    ext y
    refine and_congr_right fun _ => ⟨fun ⟨g, hg⟩ => ⟨g * g₀⁻¹, by rw [hg]; group⟩,
      fun ⟨g, hg⟩ => ⟨g * g₀, by rw [hg]; group⟩⟩
  have hYc : ∀ y ∈ gammaConjPreimage j t, ∀ g : ↥(GSpin d'.QW),
      d'.IsGammaElt (g * y * g⁻¹) → g * y * g⁻¹ ∈ gammaConjPreimage j t := by
    rintro y ⟨-, h, hh⟩ g hg
    exact ⟨hg, GSpin.map j d'.nondeg g * h, by rw [map_mul, map_mul, map_inv, hh]; group⟩
  refine finite_quot_conjOn (fun _ hy => hy.1) hYc fun c' => ?_
  rw [hYeq]
  exact finite_fibOn_gammaConjPreimage j ht₀ ht₀T c'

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
  set c₀ := gammaClassMap j (Quot.mk _ ⟨d'.torusOf t₀, t₀, ht₀, rfl⟩) with hc₀
  have hμt₀ : d.IsGammaElt (GSpin.map j d'.nondeg t₀) := (isGammaElt_map_iff j t₀).2 ht₀
  obtain ⟨g₀, ht, htT⟩ := exists_conj_torusOf_eq_out hμt₀ (gammaClassMap_mk_torusOf j ht₀).symm
  set t := g₀ * GSpin.map j d'.nondeg t₀ * g₀⁻¹
  have hYeq : {y | d'.IsGammaElt y ∧ ∃ g : ↥(GSpin d.QW),
      GSpin.map j d'.nondeg y = g * GSpin.map j d'.nondeg t₀ * g⁻¹} =
      gammaConjPreimage j t := by
    ext y
    refine and_congr_right fun _ => ⟨fun ⟨g, hg⟩ => ⟨g * g₀⁻¹, by rw [hg]; simp only [t]; group⟩,
      fun ⟨g, hg⟩ => ⟨g * g₀, by rw [hg]; simp only [t]; group⟩⟩
  rw [hYeq]
  have hYc : ∀ y ∈ gammaConjPreimage j t, ∀ g : ↥(GSpin d'.QW),
      d'.IsGammaElt (g * y * g⁻¹) → g * y * g⁻¹ ∈ gammaConjPreimage j t := by
    rintro y ⟨-, h, hh⟩ g hg
    exact ⟨hg, GSpin.map j d'.nondeg g * h, by rw [map_mul, map_mul, map_inv, hh]; group⟩
  rw [card_quot_conjOn (Y := gammaConjPreimage j t) (fun _ hy => hy.1) hYc
    (finite_fibOn_gammaConjPreimage j ht htT)]
  have := finite_gammaClass d'
  let _ : Fintype (GammaClass d') := Fintype.ofFinite _
  rw [tsum_fintype, tsum_fintype]
  have hterm : ∀ b : GammaClass d',
      (Nat.card (fibOn (gammaConjPreimage j t) b) : ℚ) / weylCard d' b =
        if gammaClassMap j b = c₀ then (weylCard d c₀ : ℚ) / weylCard d' b else 0 := by
    intro b
    split_ifs with hb
    · obtain ⟨k, hk⟩ := exists_conj_out_gammaClassMap j b
      rw [hb] at hk
      rw [← Nat.card_congr (fibOn_gammaConjPreimage_equiv j ht htT hk)]
      rfl
    · rw [fibOn_gammaConjPreimage_eq_empty j ht htT hb]; simp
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
