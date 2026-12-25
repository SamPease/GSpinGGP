/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.InducedOrbit
import GSpinGGP.GGP.LeviClassFinite
import GSpinGGP.GGP.LeviGLPart
import GSpinGGP.GGP.LeviLie
import GSpinGGP.GGP.Germs
import GSpinGGP.GGP.Steinberg
import GSpinGGP.TraceFormula.RegularSetAG

/-!
# Induced characters from a Levi subgroup

For a Levi subgroup `M = M_{F_W} × M_{F_V}` of a flag Levi datum `L` of
`G = GSpin(W) × GSpin(V)` and a conjugation-invariant function `θ^M` on `M(F)`, the induced
function `i_M^G(θ^M)` on `G(F)` is given on `G_reg(F)` by

  `D^G(x)^{1/2} (i_M^G θ^M)(x) = ∑_{y ∈ X^M(x)} D^M(y)^{1/2} θ^M(y)`

where `X^M(x)` is the set of `M(F)`-conjugacy classes of elements of `M(F)` that are
`G(F)`-conjugate to `x` (`relConjClasses L.Mamb d.G x`).

Sources:
* Thesis §3.5.3 (3.5.3.1)–(3.5.3.2), §7.3 Lemma 7.3.1, §7.4 Prop. 7.4.1(i);
* R. Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture for unitary
  groups: the archimedean case*, Astérisque 418 (2020), §3.4 (3.4.2)–(3.4.3), p. 70;
* J.-L. Waldspurger, *Une formule intégrale reliée à la conjecture locale de Gross–Prasad,
  2e partie : extension aux représentations tempérées*, arXiv:0904.0314, §2.3 (1), p. 14;
* G. van Dijk, *Computation of certain induced characters of p-adic groups*, Math. Ann. 199
  (1972), 229–240, Lemma 6(ii) p. 235, §5 p. 237, and Theorem 3 p. 238 (for supercuspidal `σ`).

## Main definitions

* `GGPData.indFun`: the induced function `i_M^G(θ^M)` on `G(F)`.

## Main results

* `GGPData.FlagLeviDatum.finite_relConjClasses_of_isSS`,
  `GGPData.FlagLeviDatum.finite_relConjClasses_of_mem_regularSet`: `X^M(x)` is finite for every
  semisimple (in particular, every regular semisimple) `x ∈ G(F)`.
* `GGPData.indFun_conj`, `GGPData.indFun_zero`, `GGPData.indFun_smul`,
  `GGPData.indFun_add_of_isSS`, `GGPData.indFun_eq_zero_of_relConjClasses_eq_empty`,
  `GGPData.indFun_of_len_eq_zero`: basic properties of `indFun`.
* `GGPData.FlagLeviDatum.mem_regularSet_of_conj_mem_regularSet`,
  `GGPData.indFun_congr_regularSet`, `GGPData.indFun_eq_sum_of_isConjInv`: behaviour on the
  regular set and representative-free sum formula.
* `GGPData.FlagLeviDatum.relConjClasses_eq_empty_of_mem_ellRegSet`,
  `GGPData.indFun_eq_zero_of_mem_ellRegSet`: for a proper flag Levi datum, `X^M(x) = ∅` and
  `indFun L θM x = 0` on the elliptic regular set `G_{ell,reg}(F)`.
* `GGPData.eqOn_charG_of_isCharacterOf_continuousOn`: a character function continuous on
  `G_reg(F)` agrees with `charG d π` on `G_reg(F)` (hence has the same germs at every semisimple
  point by `germ_congr_nhds_regularSet`).
-/

noncomputable section

open Module CliffordAlgebra MeasureTheory Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-! ## 1. Finiteness of `X^M(x)`, regularity, and elliptic vanishing -/

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace FlagLeviDatum

variable {d : GGPData F} (L : d.FlagLeviDatum)

/-- **`X^M(x)` is finite for every semisimple `x ∈ G(F)`**: `X^M(x)` embeds into the product of
the corresponding relative conjugacy class sets in the `W` and `V` factors, each finite by
`finite_relConjClasses_flagLevi`. -/
theorem finite_relConjClasses_of_isSS {x : ↥d.G}
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) :
    (relConjClasses L.Mamb d.G (x : d.ambientˣ)).Finite := by
  -- Step 1: Project semisimplicity to the `W` and `V` factors and apply the one-factor theorem.
  have hxW_ss : IsSS F (((d.fst x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :=
    isSS_algHom (AlgHom.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) hx
  have hxV_ss : IsSS F (((d.snd x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) :=
    isSS_algHom (AlgHom.snd F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) hx
  have hxW : Module.End.IsSemisimple (specP d.QW (d.fst x) : Module.End F (Fin d.m → F)) :=
    isSemisimple_specP_of_isSS d.QW (d.fst x) hxW_ss
  have hxV : Module.End.IsSemisimple (specP d.QV (d.snd x) : Module.End F d.V) :=
    isSemisimple_specP_of_isSS d.QV (d.snd x) hxV_ss
  have hfinW := finite_relConjClasses_flagLevi d.nondeg L.hsW hxW
  have hfinV := finite_relConjClasses_flagLevi d.nondeg_QV L.hsV hxV
  set MW := flagLevi (Q := d.QW) L.bW L.wtW
  set MV := flagLevi (Q := d.QV) L.bV L.wtV
  -- Step 2: Embed `X^M(x)` injectively into the product of the two factor class sets.
  let toProd : ↥L.Mamb ≃* ↥MW × ↥MV :=
    { toFun := fun m =>
        (⟨d.fst ⟨m.val, L.Mamb_le m.property⟩, by
            obtain ⟨g, hg, hgm⟩ := m.property
            have heq : (⟨m.val, L.Mamb_le m.property⟩ : ↥d.G) = g := Subtype.ext hgm.symm
            rw [heq]; exact hg.1⟩,
         ⟨d.snd ⟨m.val, L.Mamb_le m.property⟩, by
            obtain ⟨g, hg, hgm⟩ := m.property
            have heq : (⟨m.val, L.Mamb_le m.property⟩ : ↥d.G) = g := Subtype.ext hgm.symm
            rw [heq]; exact hg.2⟩)
      invFun := fun p =>
        ⟨(d.pair (p.1.val, p.2.val) : d.ambientˣ),
          ⟨d.pair (p.1.val, p.2.val), ⟨p.1.property, p.2.property⟩, rfl⟩⟩
      left_inv := fun m => Subtype.ext (Units.ext (Prod.ext rfl rfl))
      right_inv := fun p => Prod.ext (Subtype.ext (Subtype.ext (Units.ext rfl)))
        (Subtype.ext (Subtype.ext (Units.ext rfl)))
      map_mul' := fun m₁ m₂ => Prod.ext
        (Subtype.ext (by
          change d.fst (⟨m₁.val, L.Mamb_le m₁.property⟩ * ⟨m₂.val, L.Mamb_le m₂.property⟩) =
            d.fst ⟨m₁.val, L.Mamb_le m₁.property⟩ * d.fst ⟨m₂.val, L.Mamb_le m₂.property⟩
          rw [map_mul]))
        (Subtype.ext (by
          change d.snd (⟨m₁.val, L.Mamb_le m₁.property⟩ * ⟨m₂.val, L.Mamb_le m₂.property⟩) =
            d.snd ⟨m₁.val, L.Mamb_le m₁.property⟩ * d.snd ⟨m₂.val, L.Mamb_le m₂.property⟩
          rw [map_mul])) }
  let Φ : ConjClasses ↥L.Mamb → ConjClasses ↥MW × ConjClasses ↥MV :=
    fun c => (ConjClasses.map ((MonoidHom.fst ↥MW ↥MV).comp toProd.toMonoidHom) c,
              ConjClasses.map ((MonoidHom.snd ↥MW ↥MV).comp toProd.toMonoidHom) c)
  have hΦ_inj : Function.Injective Φ := by
    intro c₁ c₂ h
    obtain ⟨m₁, rfl⟩ := ConjClasses.mk_surjective c₁
    obtain ⟨m₂, rfl⟩ := ConjClasses.mk_surjective c₂
    have h1 : ConjClasses.mk (toProd m₁).1 = ConjClasses.mk (toProd m₂).1 := congrArg Prod.fst h
    have h2 : ConjClasses.mk (toProd m₁).2 = ConjClasses.mk (toProd m₂).2 := congrArg Prod.snd h
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at h1 h2
    obtain ⟨kW, hkW⟩ := h1
    obtain ⟨kV, hkV⟩ := h2
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    refine ⟨toProd.symm (kW, kV), toProd.injective ?_⟩
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
    exact Prod.ext hkW hkV
  refine Set.Finite.of_finite_image ((hfinW.prod hfinV).subset ?_) hΦ_inj.injOn
  rintro _ ⟨c, ⟨m, rfl, g, hg, hgm⟩, rfl⟩
  have hgm' : (⟨g, hg⟩ : ↥d.G) * x * (⟨g, hg⟩ : ↥d.G)⁻¹ = ⟨m.val, L.Mamb_le m.property⟩ :=
    Subtype.ext hgm
  refine ⟨⟨(toProd m).1, rfl, d.fst ⟨g, hg⟩, trivial, ?_⟩,
          ⟨(toProd m).2, rfl, d.snd ⟨g, hg⟩, trivial, ?_⟩⟩
  · have := congrArg d.fst hgm'
    simpa [map_mul, map_inv, toProd] using this
  · have := congrArg d.snd hgm'
    simpa [map_mul, map_inv, toProd] using this

/-- **`X^M(x)` is finite for every regular semisimple `x ∈ G_reg(F)`** (implicit in the sums of
Beuzart-Plessis, §3.4 (3.4.2), p. 70, and Waldspurger, §2.3 (1), p. 14; proved here). -/
theorem finite_relConjClasses_of_mem_regularSet {x : ↥d.G}
    (hx : x ∈ regularSet d.G d.lie) :
    (relConjClasses L.Mamb d.G (x : d.ambientˣ)).Finite :=
  L.finite_relConjClasses_of_isSS hx.1

/-- `D^L(m) > 0` for `m ∈ M(F)`: the characteristic polynomial of `1 − Ad m` on `𝔩` is monic, so
its trailing coefficient is nonzero. -/
theorem weylDisc_lie_pos (m : ↥L.Mamb) : 0 < weylDisc L.lie (m : d.ambientˣ) := by
  have hstab : ∀ X ∈ L.lie.toSubmodule, conjAd F (m : d.ambientˣ) X ∈ L.lie.toSubmodule :=
    fun _ hX => L.conj_mem_lie m.property hX
  rw [weylDisc, dite_eq_left_of_eq_true (eq_true hstab)]
  exact absF_pos (mt Polynomial.trailingCoeff_eq_zero.mp (LinearMap.charpoly_monic _).ne_zero)

/-- **Elements of `M(F)` that are regular in `G(F)` are regular in `M(F)`** (van Dijk,
Math. Ann. 199 (1972), Lemma 6(ii), p. 235): if `m ∈ M(F)` is `G(F)`-conjugate to
`x ∈ G_reg(F)`, then `m ∈ M_reg(F)`. -/
theorem mem_regularSet_of_conj_mem_regularSet {x : ↥d.G} (hx : x ∈ regularSet d.G d.lie)
    {m : ↥L.Mamb} {g : d.ambientˣ} (hg : g ∈ d.G)
    (hgm : g * (x : d.ambientˣ) * g⁻¹ = (m : d.ambientˣ)) :
    m ∈ regularSet L.Mamb L.lie := by
  have hconj : (⟨g, hg⟩ : ↥d.G) * x * (⟨g, hg⟩ : ↥d.G)⁻¹ = ⟨m.val, L.Mamb_le m.property⟩ :=
    Subtype.ext hgm
  have hmG : (⟨m.val, L.Mamb_le m.property⟩ : ↥d.G) ∈ regularSet d.G d.lie :=
    hconj ▸ conj_mem_regularSet d ⟨g, hg⟩ x hx
  refine ⟨hmG.1, ?_⟩
  rw [isLieAbelian_iff_forall_commute]
  have hab := isLieAbelian_iff_forall_commute.1 hmG.2
  intro X₁ hX₁ X₂ hX₂
  exact hab X₁ ⟨L.lie_le hX₁.1, hX₁.2⟩ X₂ ⟨L.lie_le hX₂.1, hX₂.2⟩

/-- One-factor obstruction to ellipticity: if a projection `π : G → GSpin(U)` sends `m ∈ G` into
`flagLevi b wt` for a proper flag stabilizer (`flagStab Fl ≠ ⊤`), then the squared contracting
cocharacter centralizes `m` and is unbounded modulo `A_G(F)`, so `m ∉ G_{ell,reg}(F)`. -/
private theorem not_mem_ellRegSet_of_mem_flagLevi_factor
    {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [TopologicalSpace U] [IsModuleTopology F U]
    {Q : QuadraticForm F U} (hQ : IsNondeg Q)
    {Fl : IsotropicFlag Q} {ι : Type*} [Fintype ι] {b : Basis ι F U} {wt : ι → ℤ}
    (hs : IsFlagSplitting Fl b wt) (hprop : flagStab Fl ≠ ⊤)
    (π : ↥d.G →* GSpin Q) (hπ : Continuous π)
    (ιG : GSpin Q →* ↥d.G) (hπι : ∀ y, π (ιG y) = y)
    (hAG : ∀ a ∈ d.AG, π a ∈ splitCentralGSpin Q)
    {m : ↥d.G} (hm : π m ∈ flagLevi (Q := Q) b wt)
    (hcent : ∀ u : GSpin Q, π m * u = u * π m → m * ιG u = ιG u * m) :
    m ∉ d.ellRegSet := by
  classical
  -- Step 1: `Q` is not a hyperbolic plane, so `P ∘ π` is trivial on `A_G(F)`
  have hnotHyp : ¬ IsHypPlane Q := fun hHyp => by
    have htop : splitCentralGSpin Q = ⊤ := by
      unfold splitCentralGSpin; exact dite_eq_left hHyp
    exact hprop (top_unique (htop ▸ splitCentralGSpin_le_flagStab Q Fl))
  have hAG_specP : ∀ a ∈ d.AG, specP Q (π a) = 1 := fun a ha => by
    have hmem := hAG a ha
    unfold splitCentralGSpin at hmem
    rw [ite_eq_right hnotHyp] at hmem
    obtain ⟨c, hc⟩ := hmem
    rw [← hc, specP_scalarGSpin_eq_one]
  -- Step 2: find a basis vector `b i₀` of strictly positive weight
  have hlen : 0 < Fl.len :=
    Nat.pos_of_ne_zero fun h0 => hprop (flagStab_eq_top_of_len_eq_zero Fl h0)
  have hlt : Fl.sub 0 < Fl.sub (Fin.last Fl.len) :=
    Fl.strictMono (Fin.mk_lt_mk.2 hlen)
  rw [Fl.sub_zero] at hlt
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_of_gt hlt)
  have hrepr0 : b.repr v ≠ 0 := fun h => hv0 (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, b.repr v i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hrepr0 (Finsupp.ext hall)
  have hwi₀ : 0 < wt i₀ := by
    have hv1 : v ∈ flagWt Fl 1 := Fl.flagWt_one.symm ▸ hv
    by_contra hle
    exact hi₀ (hs.repr_eq_zero 1 v hv1 i₀ (by omega))
  -- Step 3: lift a cocharacter `λ(τ)` with `‖τ‖ > 1`; its square centralizes `π m`
  obtain ⟨τ, hτ⟩ := NormedField.exists_one_lt_norm F
  have hτ0 : τ ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨u, hu⟩ := hs.exists_cochar_lift hQ hτ0
  have hPc : Commute (specP Q u) (specP Q (π m)) :=
    LinearEquiv.toLinearMap_injective
      (commute_of_mem_flagLevi hm (E := (specP Q u : U →ₗ[F] U)) (c := fun w => τ ^ w) hu)
  have hcomm2 : π m * u ^ 2 = u ^ 2 * π m :=
    (CentralizerSign.signTrivial_sq hQ hPc (u ^ 2) (map_pow (specP Q) u 2)).eq.symm
  have hmem_cent : ∀ n : ℕ, ιG ((u ^ 2) ^ n) ∈ Subgroup.centralizer ({m} : Set ↥d.G) := fun n => by
    rw [map_pow]
    refine (Subgroup.centralizer ({m} : Set ↥d.G)).pow_mem ?_ n
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff.1 hz]
    exact hcent (u ^ 2) hcomm2
  -- Step 4: `g ↦ b.coord i₀ (P(π g) (b i₀))` descends to `G / A_G` and is unbounded on `Z_G(m)`
  intro hmell
  set φ₀ : ↥d.G → F := fun y => b.coord i₀ (specP Q (π y) (b i₀)) with hφ₀
  have hφ₀c : Continuous φ₀ :=
    (IsModuleTopology.continuous_of_linearMap (b.coord i₀)).comp (continuous_specP_apply hπ (b i₀))
  have hφ₀AG : ∀ y₁ y₂ : ↥d.G, y₁⁻¹ * y₂ ∈ d.AG → φ₀ y₁ = φ₀ y₂ := fun y₁ y₂ h => by
    have hy₂ : y₂ = y₁ * (y₁⁻¹ * y₂) := by group
    simp only [hφ₀]
    rw [hy₂, map_mul, map_mul, hAG_specP _ h, mul_one]
  let φ : ↥d.G ⧸ d.AG → F := fun q =>
    Quotient.liftOn' q φ₀ fun y₁ y₂ h => hφ₀AG y₁ y₂ (QuotientGroup.leftRel_apply.mp h)
  have hφc : Continuous φ := hφ₀c.quotient_liftOn' _
  obtain ⟨C, hC⟩ := hmell.2.exists_bound_of_continuousOn hφc.continuousOn
  have hspec_pow : ∀ k : ℕ, specP Q (u ^ k) (b i₀) = (τ ^ wt i₀) ^ k • b i₀ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', specP_mul_apply, ih, map_smul, hu i₀, smul_smul, pow_succ]
  have hval : ∀ n : ℕ, φ (QuotientGroup.mk (ιG ((u ^ 2) ^ n))) = (τ ^ wt i₀) ^ (2 * n) :=
    fun n => by
    change b.coord i₀ (specP Q (π (ιG ((u ^ 2) ^ n))) (b i₀)) = _
    rw [hπι, ← pow_mul, hspec_pow (2 * n), map_smul, Module.Basis.coord_apply, b.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  have hnorm_gt : 1 < ‖τ ^ wt i₀‖ ^ 2 := by
    have hnat : wt i₀ = (wt i₀).toNat := (Int.toNat_of_nonneg (by omega)).symm
    have hgt1 : 1 < ‖τ ^ wt i₀‖ := by
      rw [hnat, zpow_natCast, norm_pow]
      exact one_lt_pow₀ hτ (by omega)
    exact one_lt_pow₀ hgt1 (by decide)
  have htend := Filter.tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt hnorm_gt) (C + 1)
  obtain ⟨n, hn⟩ := htend.exists
  have hle := hC _ ⟨ιG ((u ^ 2) ^ n), hmem_cent n, rfl⟩
  rw [hval n, norm_pow, pow_mul] at hle
  linarith

/-- **No elliptic regular element is conjugate into a proper flag Levi subgroup** (van Dijk 1972,
§5, p. 237: the induced character vanishes outside `(M ∩ G')^G`; an elliptic regular element is
not in this set when `M` is proper): for a proper flag pair, `X^M(x) = ∅` for every
`x ∈ G_{ell,reg}(F)`. -/
theorem relConjClasses_eq_empty_of_mem_ellRegSet (hprop : d.IsProperFlagPair L.FW L.FV)
    {x : ↥d.G} (hx : x ∈ d.ellRegSet) :
    relConjClasses L.Mamb d.G (x : d.ambientˣ) = ∅ := by
  -- Step 1: A conjugate in `M` remains elliptic regular; properness gives one proper factor.
  rw [relConjClasses_eq_empty_iff]
  intro g hg hmM
  let mG : ↥d.G := ⟨g * (x : d.ambientˣ) * g⁻¹,
    d.G.mul_mem (d.G.mul_mem hg x.property) (d.G.inv_mem hg)⟩
  have hmG_ell : mG ∈ d.ellRegSet := by
    have heq : (⟨g, hg⟩ : ↥d.G) * x * (⟨g, hg⟩ : ↥d.G)⁻¹ = mG := Subtype.ext rfl
    exact heq ▸ conj_mem_ellRegSet d ⟨g, hg⟩ hx
  have hmG_M : mG ∈ L.M := by
    obtain ⟨m', hm', heq⟩ := hmM
    have : mG = m' := Subtype.ext heq.symm
    exact this ▸ hm'
  have hWV : flagStab L.FW ≠ ⊤ ∨ flagStab L.FV ≠ ⊤ := by
    by_contra hall
    push Not at hall
    exact hprop (by
      rw [whittB, hall.1, hall.2, Subgroup.comap_top, Subgroup.comap_top, inf_top_eq])
  -- Step 2: Apply the shared one-factor obstruction on the proper side (`W` or `V`).
  rcases hWV with hW | hV
  · exact not_mem_ellRegSet_of_mem_flagLevi_factor d.nondeg L.hsW hW
      d.fst d.continuous_fst (d.pair.comp (MonoidHom.inl _ _)) (fun _ => rfl)
      (fun a ha => by obtain ⟨p, hp, rfl⟩ := ha; exact hp.1)
      hmG_M.1
      (fun u hu => by
        rw [← d.pair_fst_snd mG]
        change d.pair (d.fst mG, d.snd mG) * d.pair (u, 1) =
          d.pair (u, 1) * d.pair (d.fst mG, d.snd mG)
        rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, hu, mul_one, one_mul])
      hmG_ell
  · exact not_mem_ellRegSet_of_mem_flagLevi_factor d.nondeg_QV L.hsV hV
      d.snd d.continuous_snd (d.pair.comp (MonoidHom.inr _ _)) (fun _ => rfl)
      (fun a ha => by obtain ⟨p, hp, rfl⟩ := ha; exact hp.2)
      hmG_M.2
      (fun u hu => by
        rw [← d.pair_fst_snd mG]
        change d.pair (d.fst mG, d.snd mG) * d.pair (1, u) =
          d.pair (1, u) * d.pair (d.fst mG, d.snd mG)
        rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, hu, mul_one, one_mul])
      hmG_ell

end FlagLeviDatum

/-! ## 2. The induced function `i_M^G(θ^M)` and its basic properties -/

section IndFun

variable (d : GGPData F)

/-- **The induced function `i_M^G(θ^M)` on `G(F)`** (Thesis §3.5.3 (3.5.3.1); Beuzart-Plessis,
Astérisque 418, §3.4 (3.4.2), p. 70; Waldspurger, arXiv:0904.0314, §2.3 (1), p. 14; van Dijk,
Math. Ann. 199 (1972), Theorem 3(ii), p. 238, for supercuspidal `σ`, with the sum written over
`W(A, A_Γ)`):

  `(i_M^G θ^M)(x) = D^G(x)^{-1/2} ∑_{c ∈ X^M(x)} D^M(x_c)^{1/2} θ^M(x_c)`,

where `X^M(x) = relConjClasses L.Mamb d.G x` is the set of `M(F)`-conjugacy classes of elements
of `M(F)` that are `G(F)`-conjugate to `x`, finite for every semisimple `x`
(`FlagLeviDatum.finite_relConjClasses_of_isSS`).  The sources state this for `x ∈ G_reg(F)`
(Waldspurger) or almost all strongly regular `x` (Beuzart-Plessis).  Elsewhere the same expression
is only a convention: it is a finite sum for semisimple `x`, and has no meaning for non-semisimple
`x`.  Characters and germs do not see these values.  When `θ^M` is `M(F)`-conjugation-invariant on
`M(F) ∩ G(F)·x` (for instance, on `M_reg(F)` for `x ∈ G_reg(F)`), the summand does not depend on
the chosen representative `Quotient.out c` (`indFun_eq_sum_of_isConjInv`). -/
noncomputable def indFun (L : d.FlagLeviDatum) (θM : ↥L.Mamb → ℂ) (x : ↥d.G) : ℂ :=
  ((Real.sqrt (weylDisc d.lie (x : d.ambientˣ)) : ℂ))⁻¹ *
    ∑ᶠ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
      (Real.sqrt (weylDisc L.lie ((Quotient.out c : ↥L.Mamb) : d.ambientˣ)) : ℂ) *
        θM (Quotient.out c)

/-- The formula in the form of Thesis §3.5.3 (3.5.3.1) / Beuzart-Plessis §3.4 (3.4.2):
`D^G(x)^{1/2} (i_M^G θ^M)(x) = ∑_{c ∈ X^M(x)} D^M(x_c)^{1/2} θ^M(x_c)`. -/
theorem sqrt_weylDisc_mul_indFun (L : d.FlagLeviDatum) (θM : ↥L.Mamb → ℂ) (x : ↥d.G) :
    (Real.sqrt (weylDisc d.lie (x : d.ambientˣ)) : ℂ) * d.indFun L θM x =
      ∑ᶠ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
        (Real.sqrt (weylDisc L.lie ((Quotient.out c : ↥L.Mamb) : d.ambientˣ)) : ℂ) *
          θM (Quotient.out c) := by
  unfold indFun
  have hne : (Real.sqrt (weylDisc d.lie (x : d.ambientˣ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (weylDisc_pos d x)).ne'
  rw [mul_inv_cancel_left₀ hne]

/-- **`i_M^G(θ^M)` is conjugation-invariant on `G(F)`** (Thesis §3.5.3; Waldspurger,
arXiv:0904.0314, §2.3, p. 14; van Dijk 1972, Theorem 3(i), p. 238). -/
theorem indFun_conj (L : d.FlagLeviDatum) (θM : ↥L.Mamb → ℂ) (g x : ↥d.G) :
    d.indFun L θM (g * x * g⁻¹) = d.indFun L θM x := by
  unfold indFun
  have hcoe : ((g * x * g⁻¹ : ↥d.G) : d.ambientˣ) =
      (g : d.ambientˣ) * (x : d.ambientˣ) * (g : d.ambientˣ)⁻¹ := by simp
  have hD : weylDisc d.lie ((g * x * g⁻¹ : ↥d.G) : d.ambientˣ) =
      weylDisc d.lie (x : d.ambientˣ) := by
    rw [hcoe]
    refine weylDisc_units_conj d.lie _ (le_antisymm ?_ fun X hX => ?_) _
    · rintro _ ⟨X, hX, rfl⟩; exact lie_conj_stable d g X hX
    · exact ⟨_, lie_conj_stable d g⁻¹ X hX, by simp [mul_assoc]⟩
  rw [hD, hcoe, relConjClasses_conj g.property]

/-- `i_M^G(0) = 0`. -/
theorem indFun_zero (L : d.FlagLeviDatum) (x : ↥d.G) :
    d.indFun L 0 x = 0 := by
  unfold indFun; simp

/-- `i_M^G(a • θ^M) = a · i_M^G(θ^M)`. -/
theorem indFun_smul (L : d.FlagLeviDatum) (a : ℂ) (θM : ↥L.Mamb → ℂ) (x : ↥d.G) :
    d.indFun L (a • θM) x = a * d.indFun L θM x := by
  unfold indFun
  have hterm : ∀ c : ConjClasses ↥L.Mamb,
      (Real.sqrt (weylDisc L.lie ((Quotient.out c : ↥L.Mamb) : d.ambientˣ)) : ℂ) *
        (a • θM) (Quotient.out c) =
      a * ((Real.sqrt (weylDisc L.lie ((Quotient.out c : ↥L.Mamb) : d.ambientˣ)) : ℂ) *
        θM (Quotient.out c)) := fun c => by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hterm, ← mul_finsum_mem]
  ring

/-- `i_M^G(θ₁ + θ₂)(x) = i_M^G(θ₁)(x) + i_M^G(θ₂)(x)` at every semisimple `x ∈ G(F)`
(`FlagLeviDatum.finite_relConjClasses_of_isSS`). -/
theorem indFun_add_of_isSS (L : d.FlagLeviDatum) (θ₁ θ₂ : ↥L.Mamb → ℂ) {x : ↥d.G}
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) :
    d.indFun L (θ₁ + θ₂) x = d.indFun L θ₁ x + d.indFun L θ₂ x := by
  unfold indFun
  have hfin := L.finite_relConjClasses_of_isSS hx
  simp_rw [Pi.add_apply, mul_add]
  rw [finsum_mem_add_distrib' (hfin.subset Set.inter_subset_left)
      (hfin.subset Set.inter_subset_left), mul_add]

/-- `i_M^G(θ^M)(x) = 0` when no `G(F)`-conjugate of `x` lies in `M(F)` (`X^M(x) = ∅`). -/
theorem indFun_eq_zero_of_relConjClasses_eq_empty (L : d.FlagLeviDatum) (θM : ↥L.Mamb → ℂ)
    {x : ↥d.G} (hempty : relConjClasses L.Mamb d.G (x : d.ambientˣ) = ∅) :
    d.indFun L θM x = 0 := by
  unfold indFun
  rw [hempty, finsum_mem_empty, mul_zero]

/-- **`i_M^G(θ^M)` vanishes on `G_{ell,reg}(F)` for every proper Levi subgroup** (van Dijk 1972,
§5, p. 237: the induced character vanishes outside `(M ∩ G')^G`; an elliptic regular element is
not in this set when `M` is proper). -/
theorem indFun_eq_zero_of_mem_ellRegSet (L : d.FlagLeviDatum)
    (hprop : d.IsProperFlagPair L.FW L.FV) (θM : ↥L.Mamb → ℂ)
    {x : ↥d.G} (hx : x ∈ d.ellRegSet) :
    d.indFun L θM x = 0 :=
  d.indFun_eq_zero_of_relConjClasses_eq_empty L θM
    (L.relConjClasses_eq_empty_of_mem_ellRegSet hprop hx)

private theorem flagLevi_and_lie_eq_top_of_len_eq_zero {U : Type*} [AddCommGroup U] [Module F U]
    {Q : QuadraticForm F U} {Fl : IsotropicFlag Q} {ι : Type*} [Fintype ι]
    {b : Basis ι F U} {wt : ι → ℤ} (hs : IsFlagSplitting Fl b wt) (hlen : Fl.len = 0) :
    flagLevi (Q := Q) b wt = ⊤ ∧ flagLeviLie Q b wt = gspin Q := by
  have hwt0 : ∀ j : ι, wt j = 0 := fun j => by
    have h1 := hs.wt_le j
    have h2 := hs.neg_len_le j
    omega
  have hproj : ∀ w : ℤ, wtProj b wt w = if w = 0 then LinearMap.id else 0 := fun w => by
    refine b.ext fun j => ?_
    rw [wtProj_basis, hwt0 j]
    by_cases hw : w = 0
    · subst hw; simp
    · simp [hw, Ne.symm hw]
  refine ⟨?_, ?_⟩
  · ext g
    simp only [Subgroup.mem_top, iff_true]
    intro w
    rw [hproj w]
    split_ifs <;> simp
  · ext X
    simp only [mem_flagLeviLie, and_iff_left_iff_imp]
    intro _ w
    rw [hproj w]
    split_ifs <;> simp

/-- **Degenerate case `M = G` (empty flags)**: when both flags are empty (`M = G`, `𝔩 = 𝔤`) and
`θM` is `M`-conjugation-invariant on the conjugacy class of `x`, `indFun L θM x = θM x`. -/
theorem indFun_of_len_eq_zero (L : d.FlagLeviDatum) (hW : L.FW.len = 0) (hV : L.FV.len = 0)
    (θM : ↥L.Mamb → ℂ) (x : ↥d.G) (hxM : (x : d.ambientˣ) ∈ L.Mamb)
    (hconj : ∀ m : ↥L.Mamb, θM (m * ⟨(x : d.ambientˣ), hxM⟩ * m⁻¹) =
      θM ⟨(x : d.ambientˣ), hxM⟩) :
    d.indFun L θM x = θM ⟨(x : d.ambientˣ), hxM⟩ := by
  obtain ⟨hMW, hLW⟩ := flagLevi_and_lie_eq_top_of_len_eq_zero L.hsW hW
  obtain ⟨hMV, hLV⟩ := flagLevi_and_lie_eq_top_of_len_eq_zero L.hsV hV
  have hM : ∀ g : d.ambientˣ, g ∈ d.G → g ∈ L.Mamb := fun g hg =>
    ⟨⟨g, hg⟩, ⟨hMW.symm ▸ trivial, hMV.symm ▸ trivial⟩, rfl⟩
  have hL : L.lie = d.lie := by
    ext X
    change (X.1 ∈ flagLeviLie d.QW L.bW L.wtW ∧ X.2 ∈ flagLeviLie d.QV L.bV L.wtV) ↔
      (X.1 ∈ gspin d.QW ∧ X.2 ∈ gspin d.QV)
    rw [hLW, hLV]
  have hrel : relConjClasses L.Mamb d.G (x : d.ambientˣ) =
      {ConjClasses.mk (⟨(x : d.ambientˣ), hxM⟩ : ↥L.Mamb)} := by
    ext c
    refine ⟨fun ⟨h, hh, g, hg, hgm⟩ => ?_,
      fun hc => ⟨⟨(x : d.ambientˣ), hxM⟩, hc.symm, 1, d.G.one_mem, by group⟩⟩
    rw [Set.mem_singleton_iff, ← hh, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    refine ⟨⟨g, hM g hg⟩⁻¹, Subtype.ext ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
    rw [← hgm]; group
  unfold indFun
  rw [hrel, finsum_mem_singleton]
  set y : ↥L.Mamb := Quotient.out (ConjClasses.mk (⟨(x : d.ambientˣ), hxM⟩ : ↥L.Mamb))
  have hy_eq : ConjClasses.mk y = ConjClasses.mk (⟨(x : d.ambientˣ), hxM⟩ : ↥L.Mamb) :=
    Quotient.out_eq _
  obtain ⟨m, hm⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 hy_eq.symm)
  have hθ : θM y = θM ⟨(x : d.ambientˣ), hxM⟩ := hm ▸ hconj m
  have hD : weylDisc L.lie (y : d.ambientˣ) = weylDisc d.lie (x : d.ambientˣ) := by
    have hm_val : (y : d.ambientˣ) = (m : d.ambientˣ) * (x : d.ambientˣ) * (m : d.ambientˣ)⁻¹ := by
      have := congrArg Subtype.val hm
      simpa [Subgroup.coe_mul, Subgroup.coe_inv] using this.symm
    rw [hm_val, L.weylDisc_lie_conj m.property, hL]
  rw [hθ, hD]
  have hne : (Real.sqrt (weylDisc d.lie (x : d.ambientˣ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (weylDisc_pos d x)).ne'
  rw [inv_mul_cancel_left₀ hne]

/-- **On `G_reg(F)`, `i_M^G(θ^M)` depends only on the values of `θ^M` on `M_reg(F)`**
(`FlagLeviDatum.mem_regularSet_of_conj_mem_regularSet`). -/
theorem indFun_congr_regularSet (L : d.FlagLeviDatum) {θ₁ θ₂ : ↥L.Mamb → ℂ}
    (heq : Set.EqOn θ₁ θ₂ (regularSet L.Mamb L.lie))
    {x : ↥d.G} (hx : x ∈ regularSet d.G d.lie) :
    d.indFun L θ₁ x = d.indFun L θ₂ x := by
  unfold indFun
  congr 1
  refine finsum_mem_congr rfl fun c hc => ?_
  have hout_eq : ConjClasses.mk (Quotient.out c : ↥L.Mamb) = c := Quotient.out_eq c
  have hout : ConjClasses.mk (Quotient.out c : ↥L.Mamb) ∈
      relConjClasses L.Mamb d.G (x : d.ambientˣ) := hout_eq.symm ▸ hc
  obtain ⟨g, hg, hgm⟩ := (mem_relConjClasses_mk L.Mamb_le (Quotient.out c)).1 hout
  rw [heq (L.mem_regularSet_of_conj_mem_regularSet hx hg hgm)]

/-- **Representative-free sum formula**: when `θ^M` is `M(F)`-conjugation-invariant on
`M(F) ∩ G(F)·x`, `i_M^G(θ^M)(x)` equals the sum over any finite set of representatives `S` of
`X^M(x)`, independent of `Quotient.out` (Waldspurger, arXiv:0904.0314, §2.3 (1), p. 14;
Beuzart-Plessis, Astérisque 418, §3.4 (3.4.2), p. 70). -/
theorem indFun_eq_sum_of_isConjInv (L : d.FlagLeviDatum) (θM : ↥L.Mamb → ℂ) {x : ↥d.G}
    (hinv : ∀ m k : ↥L.Mamb, (∃ g ∈ d.G, g * (x : d.ambientˣ) * g⁻¹ = (m : d.ambientˣ)) →
      θM (k * m * k⁻¹) = θM m)
    {S : Finset ↥L.Mamb}
    (hS_mem : ∀ m ∈ S, ∃ g ∈ d.G, g * (x : d.ambientˣ) * g⁻¹ = (m : d.ambientˣ))
    (hS_inj : Set.InjOn (ConjClasses.mk : ↥L.Mamb → ConjClasses ↥L.Mamb) (S : Set ↥L.Mamb))
    (hS_surj : ∀ c ∈ relConjClasses L.Mamb d.G (x : d.ambientˣ),
      ∃ m ∈ S, ConjClasses.mk m = c) :
    d.indFun L θM x =
      ((Real.sqrt (weylDisc d.lie (x : d.ambientˣ)) : ℂ))⁻¹ *
        ∑ m ∈ S, (Real.sqrt (weylDisc L.lie (m : d.ambientˣ)) : ℂ) * θM m := by
  classical
  unfold indFun
  congr 1
  have hset : relConjClasses L.Mamb d.G (x : d.ambientˣ) =
      ((S.image (ConjClasses.mk : ↥L.Mamb → ConjClasses ↥L.Mamb)) : Set (ConjClasses ↥L.Mamb)) := by
    ext c
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    refine ⟨hS_surj c, ?_⟩
    rintro ⟨m, hmS, rfl⟩
    exact (mem_relConjClasses_mk L.Mamb_le m).2 (hS_mem m hmS)
  rw [hset, finsum_mem_coe_finset, Finset.sum_image (fun a ha b hb h => hS_inj ha hb h)]
  refine Finset.sum_congr rfl fun m hm => ?_
  set y : ↥L.Mamb := Quotient.out (ConjClasses.mk m)
  have hy_eq : ConjClasses.mk y = ConjClasses.mk m := Quotient.out_eq _
  obtain ⟨k, hk⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 hy_eq.symm)
  have hθ : θM y = θM m := hk ▸ hinv m k (hS_mem m hm)
  have hD : weylDisc L.lie (y : d.ambientˣ) = weylDisc L.lie (m : d.ambientˣ) := by
    have hk_val : (y : d.ambientˣ) = (k : d.ambientˣ) * (m : d.ambientˣ) * (k : d.ambientˣ)⁻¹ := by
      have := congrArg Subtype.val hk
      simpa [Subgroup.coe_mul, Subgroup.coe_inv] using this.symm
    rw [hk_val, L.weylDisc_lie_conj k.property]
  rw [hθ, hD]

/-- **Pointwise identification on `G_reg(F)` from a character distribution**: if a function `θ`
continuous on `G_reg(F)` represents the distribution character of `π^∞`, then `charG d π = θ`
pointwise on `G_reg(F)` (two characters of `π` agree almost everywhere, and `G_reg(F)` is open,
`hc_regularSet_open_conull`).  Combined with `germ_congr_nhds_regularSet`, both functions have
the same germs at every semisimple point. -/
theorem eqOn_charG_of_isCharacterOf_continuousOn (π : UnitaryRep ↥d.G) {θ : ↥d.G → ℂ}
    (hchar : (smoothRep π).IsCharacterOf θ) (hcont : ContinuousOn θ (regularSet d.G d.lie)) :
    Set.EqOn (charG d π) θ (regularSet d.G d.lie) := by
  rw [charG_eq_characterOn]
  have hchar' : IsCharacterOf π θ := (congrFun (isCharacterOf_smoothRep π) θ).mp hchar
  obtain ⟨hchar_on, hcont_on⟩ :=
    characterOn_spec π (regularSet d.G d.lie) ⟨θ, hchar', hcont⟩
  have hae : characterOn π (regularSet d.G d.lie) =ᵐ[(Measure.haar : Measure ↥d.G)] θ :=
    hchar_on.ae_eq hchar'
  exact MeasureTheory.Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hae)
    (hc_regularSet_open_conull d).1 hcont_on hcont

end IndFun

end GGPData

end GSpinGGP
