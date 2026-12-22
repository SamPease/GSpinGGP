/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.ConjLocalSurj
import GSpinGGP.Foundations.FixedTrace
import GSpinGGP.Literature.HarishChandraLevi
import GSpinGGP.Literature.SmoothRepresentations
import GSpinGGP.TraceFormula.LeviProductGerm
import GSpinGGP.TraceFormula.ParIndFiniteLength
import GSpinGGP.TraceFormula.CartanRegular
import GSpinGGP.TraceFormula.RegularSetAG

/-!
# The character of a representation of a Levi subgroup is a product

Let `M` be the Levi subgroup attached to a flag Levi datum `L`, `ι : G̃(F) → M(F)` the embedding of
the group of the weight-zero spaces (`IsLeviMap`) and `C` the `GL`-part of `M` (`glPart`), so that
`(c, g) ↦ c · ι g` maps `C × G̃(F)` onto `M(F)` (Thesis §5.1.2, §9.3 (9.3.1)–(9.3.3)).

* `regularSet_Mamb_mem_nhds`: the regular semisimple set of `M(F)` is open;
* `IsLeviMap.mul_grpHom_mem_regularSet`: `c · ι g` is regular for `c`, `g` regular;
* `smoothRep_isIrreducible_isAdmissible_Mamb`: `σ^∞` is irreducible and admissible;
* `IsLeviMap.characterOn_levi_eq_mul`: for an irreducible unitary `σ` of `M(F)` containing `σ̃`
  along `ι`, `σ^∞` pulls back to `ρ_C ⊠ σ̃^∞` on `C × G̃(F)`, and
  `θ_σ(c · ι g) = θ_{ρ_C}(c) θ_σ̃(g)` on regular elements.

With `IsLeviMap.germ_levi_prod` (`TraceFormula/LeviProductGerm.lean`) this gives the germs of `θ_σ`
at `ι t` as products.

Sources: Thesis §9.3 (9.3.4)–(9.3.6); Waldspurger, *Une formule intégrale reliée à la
conjecture locale de Gross-Prasad, 2e partie*, arXiv 0904.0314, §7.2; Flath, PSPUM 33
Part 1 (1979), Theorem 1.
-/

noncomputable section

open Module CliffordAlgebra Topology MeasureTheory Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP.GGPData.FlagLeviDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}
  {L : d.FlagLeviDatum} {d' : GGPData F} {Φ : d'.ambient →ₐ[F] d.ambient}

/-- **The regular semisimple set of `M(F)` is open**, as a neighbourhood of each of its points `m`:
an element of `M(F)` near `m` is `M(F)`-conjugate to `m e^Y` with `Y ∈ 𝔪_m` small
(`eventually_eq_expA_mul_expA_conj`), every element of the abelian `𝔪_m` is regular semisimple in
it, and then `m e^Y` is regular (`exists_nhds_isRegularSS_mul_expA`). -/
theorem regularSet_Mamb_mem_nhds (L : d.FlagLeviDatum) {m : ↥L.Mamb}
    (hm : m ∈ regularSet L.Mamb L.lie) : regularSet L.Mamb L.lie ∈ 𝓝 m := by
  obtain ⟨hss, hab⟩ : IsRegularSS L.lie ((m : d.ambientˣ) : d.ambient) := hm
  obtain ⟨z, hz, -, hzm⟩ := L.exists_grpCentralizer_eq_lieCentralizer_eq m hss
  -- every element of `𝔪_m = 𝔤_z` is regular semisimple in it
  have hreg : ∀ Y ∈ lieCentralizer L.lie ((m : d.ambientˣ) : d.ambient),
      IsRegularSS (lieCentralizer L.lie ((m : d.ambientˣ) : d.ambient)) Y := by
    rw [hzm] at hab ⊢
    exact fun Y hY => isRegularSS_lieCentralizer_of_mem_regularSet d (g := z) ⟨hz, hab⟩ hY
  obtain ⟨U, hU, hUreg⟩ := exists_nhds_isRegularSS_mul_expA F L.lie hss (m : d.ambientˣ).isUnit
  -- `1 - Ad m` is injective on `𝔪 / 𝔪_m`, since `ad m` is semisimple
  have hη : descentJac L.lie (m : d.ambientˣ) (m : d.ambientˣ) ≠ 0 := by
    refine (descentJac_ne_zero_iff (fun X hX => L.conj_mem_lie m.2 hX) (Commute.refl _)).mpr
      fun Y _ hY => ?_
    set a : d.ambient := ((m : d.ambientˣ) : d.ambient)
    set ai : d.ambient := (((m : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient)
    have hia : ai * a = 1 := Units.inv_mul _
    have h1 : a * Y - Y * a = -((Y - a * Y * ai) * a) := by
      rw [sub_mul, mul_assoc (a * Y), hia, mul_one, neg_sub]
    have h2 : (LieAlgebra.ad F d.ambient a ^ 2) Y = 0 := by
      rw [pow_two, mul_apply_eq_comp, LieAlgebra.ad_apply, LieAlgebra.ad_apply, Ring.lie_def,
        Ring.lie_def, h1, mul_neg, neg_mul, ← mul_assoc, hY, sub_self]
    have h3 : Y ∈ LinearMap.ker (LieAlgebra.ad F d.ambient a) := by
      rw [← ker_pow_eq_ker_of_isSemisimple
        (LieAlgebra.ad_isSemisimple_of_isSemisimple_mulLeft hss) two_pos]
      exact h2
    exact sub_eq_zero.mp h3
  obtain ⟨U', hU', hneg⟩ := expA_mul_expA_neg F (A := d.ambient)
  have hev := eventually_eq_expA_mul_expA_conj (F := F) (H := L.Mamb) (𝔥 := L.lie)
    (L.eventually_expA_mem_Mamb.mono fun X h hX => (h hX).elim fun g hg => ⟨g, g.2, hg⟩)
    L.eventually_mem_lie_of_expA_mem_Mamb m.2 (Commute.refl _)
    (fun X hX => L.conj_mem_lie m.2 hX) hη (inter_mem (inter_mem hU hU') L.eventually_expA_mem_Mamb)
  have hval : Continuous fun x : ↥L.Mamb => ((x : d.ambientˣ) : d.ambient) :=
    Units.continuous_val.comp continuous_subtypeVal
  filter_upwards [hval.continuousAt.eventually hev] with x hx
  obtain ⟨Q, hQ, ⟨⟨-, hQU⟩, hQM⟩, Y, hY, hYc, ⟨⟨hYU, -⟩, -⟩, hxQ⟩ := hx x x.2 rfl
  obtain ⟨q, hq⟩ := hQM hQ
  have hYm := mem_lieCentralizer.mpr ⟨hY, hYc⟩
  have hqi : (((q : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) = expA F (-Q) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hq]; exact hneg Q hQU)
  change IsRegularSS L.lie ((x : d.ambientˣ) : d.ambient)
  rw [hxQ, ← hq, ← hqi]
  exact isRegularSS_conj_of_ad L.Mamb L.lie (fun g X hX => L.conj_mem_lie g.2 hX) q
    (hUreg Y hYU hYm (hreg Y hYm))

/-- `M ≃ₜ* M` for the two models of the Levi subgroup, in `G(F)` and in the units of
`C(W) × C(V)`. -/
def equivMamb (L : d.FlagLeviDatum) : ↥L.M ≃ₜ* ↥L.Mamb where
  toMulEquiv := L.M.equivMapOfInjective d.G.subtype d.G.subtype_injective
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.mpr
      (Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_)
    refine continuous_subtypeVal.congr fun x => ?_
    exact (congrArg Subtype.val ((L.M.equivMapOfInjective d.G.subtype
      d.G.subtype_injective).apply_symm_apply x)).symm

/-- `M(F) ≃ₜ* P/U`, `m ↦ m U`. -/
def equivLeviQuot (L : d.FlagLeviDatum) : ↥L.Mamb ≃ₜ* d.LeviQuot L.FW L.FV :=
  L.equivMamb.symm.trans L.isLevi.leviQuotContinuousMulEquiv

theorem equivLeviQuot_apply (L : d.FlagLeviDatum) (m : ↥L.Mamb) (p : ↥(d.whittB L.FW L.FV))
    (hp : ((p : ↥d.G) : d.ambientˣ) = m) : L.equivLeviQuot m = QuotientGroup.mk p := by
  have h : ((L.equivMamb.symm m : ↥L.M) : ↥d.G) = p :=
    Subtype.ext ((congrArg Subtype.val (L.equivMamb.apply_symm_apply m)).trans hp.symm)
  exact congrArg QuotientGroup.mk (Subtype.ext h)

/-- **`σ^∞` is irreducible and admissible** for an irreducible unitary representation `σ` of
`M(F)`: transport `smoothRep_isIrreducible_isAdmissible_leviQuot` along `M(F) ≃ P/U`
(`equivLeviQuot`). -/
theorem smoothRep_isIrreducible_isAdmissible_Mamb (L : d.FlagLeviDatum) {σ : UnitaryRep ↥L.Mamb}
    (hσ : σ.IsIrreducible) : (smoothRep σ).IsIrreducible ∧ (smoothRep σ).IsAdmissible := by
  let E : d.LeviQuot L.FW L.FV ≃ₜ* ↥L.Mamb := L.equivLeviQuot.symm
  obtain ⟨hirr, hadm⟩ :=
    d.smoothRep_isIrreducible_isAdmissible_leviQuot ((UnitaryRep.isIrreducible_comapCME E σ).2 hσ)
  let e : (smoothRep (σ.comapCME E)).Equiv
      ((smoothRep σ).comp (E : d.LeviQuot L.FW L.FV ≃* ↥L.Mamb).toMonoidHom) :=
    { toLinearEquiv := LinearEquiv.ofEq _ _ (smoothVectors_comapCME E σ)
      isIntertwining' := fun _ => LinearMap.ext fun _ => rfl }
  let e' : Representation.Equiv
      ((smoothRep (σ.comapCME E)).comp E.symm.toMulEquiv.toMonoidHom) (smoothRep σ) :=
    { toLinearEquiv := LinearEquiv.ofEq _ _ (smoothVectors_comapCME E σ)
      isIntertwining' := fun g => LinearMap.ext fun v => Subtype.ext <| by
        change (σ.ρ (E (E.symm g))) v = σ.ρ g v
        rw [ContinuousMulEquiv.apply_symm_apply] }
  refine ⟨(MonoidHom.isIrreducible_comp_surjective_iff
    (E : d.LeviQuot L.FW L.FV ≃* ↥L.Mamb).toMonoidHom E.surjective _).1 (e.isIrreducible hirr), ?_⟩
  have h1 := hadm.comp_continuousMulEquiv E.symm
  have := h1.1
  refine ⟨Representation.IsSmooth.of_injective e'.symm.toIntertwiningMap
    e'.symm.toLinearEquiv.injective, fun K hKo hKc => ?_⟩
  have := h1.2 K hKo hKc
  exact Module.Finite.equiv (e'.res K.subtype).invariantsLinearEquiv

namespace IsLeviMap

/-- **`c · ι g` is regular in `M(F)` when `c` is regular in `C` and `g` in `G̃(F)`**. -/
theorem mul_grpHom_mem_regularSet (hΦ : L.IsLeviMap Φ) {c : ↥L.glPart}
    (hc : c ∈ regularSet L.glPart L.glLie) {g : ↥d'.G} (hg : g ∈ regularSet d'.G d'.lie) :
    Subgroup.inclusion L.glPart_le c * hΦ.grpHom g ∈ regularSet L.Mamb L.lie := by
  obtain ⟨hcss, hcab⟩ : IsRegularSS L.glLie ((c : d.ambientˣ) : d.ambient) := hc
  obtain ⟨hgss, hgab⟩ : IsRegularSS d'.lie ((g : d'.ambientˣ) : d'.ambient) := hg
  rw [isLieAbelian_iff_forall_commute] at hcab hgab
  set a : d.ambient := ((c : d.ambientˣ) : d.ambient)
  set b : d'.ambient := ((g : d'.ambientˣ) : d'.ambient)
  set ai : d.ambient := (((c : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient)
  set bi : d'.ambient := (((g : d'.ambientˣ)⁻¹ : d'.ambientˣ) : d'.ambient)
  have hai : a * ai = 1 := Units.mul_inv _
  have hia : ai * a = 1 := Units.inv_mul _
  have hbi : b * bi = 1 := Units.mul_inv _
  have hib : bi * b = 1 := Units.inv_mul _
  have hab : Commute a (Φ b) := hΦ.commute_of_mem_glPart c.2 b
  change IsRegularSS L.lie (a * Φ b)
  -- the centralizer of `a Φ(b)` splits
  have hsplit : ∀ X ∈ lieCentralizer L.lie (a * Φ b), ∃ Z ∈ lieCentralizer L.glLie a,
      ∃ Y ∈ lieCentralizer d'.lie b, X = Z + Φ Y := by
    intro X hX
    obtain ⟨hXl, hXc⟩ := mem_lieCentralizer.mp hX
    obtain ⟨Y, hY, hZ⟩ := hΦ.exists_sub_mem_glLieZero hXl
    set Z := X - Φ Y with hZdef
    have hXe : X = Z + Φ Y := by rw [hZdef, sub_add_cancel]
    have hZb : Commute Z (Φ b) := hΦ.commute_of_mem_glLie (L.glLieZero_le hZ) b
    -- conjugate by `a Φ(b)`: `a Z a⁻¹ - Z = Φ(Y - b Y b⁻¹)`, which is `0`
    have hbY : b * Y * bi ∈ d'.lie := d'.conj_mem_lie_of_mem g g.2 Y hY
    have haZ : a * Z * ai ∈ L.glLieZero := L.conj_mem_glLieZero c.2 hZ
    have h1 : a * Φ b * Z * (Φ bi * ai) = a * Z * ai := by
      rw [mul_assoc a, ← hZb.eq, ← mul_assoc, ← mul_assoc, mul_assoc (a * Z), ← map_mul, hbi,
        map_one, mul_one]
    have h2 : a * Φ b * Φ Y * (Φ bi * ai) = Φ (b * Y * bi) := by
      rw [show a * Φ b * Φ Y * (Φ bi * ai) = a * Φ (b * Y * bi) * ai by
        simp only [map_mul, mul_assoc], (hΦ.commute_of_mem_glPart c.2 _).eq, mul_assoc, hai,
        mul_one]
    have h3 : a * Z * ai + Φ (b * Y * bi) = Z + Φ Y := by
      rw [← h1, ← h2, ← add_mul, ← mul_add, ← hXe, hXc, mul_assoc, ← mul_assoc (a * Φ b),
        mul_assoc a, ← map_mul, hbi, map_one, mul_one, hai, mul_one]
    have h4 : Φ (Y - b * Y * bi) = 0 := by
      refine hΦ.eq_zero_of_map_mem_glLieZero (d'.lie.sub_mem hY hbY) ?_
      have e : Φ (Y - b * Y * bi) = a * Z * ai - Z := by
        rw [map_sub, sub_eq_sub_iff_add_eq_add, add_comm (Φ Y), ← h3]
      rw [e]
      exact L.glLieZero.sub_mem haZ hZ
    have h5 : Y = b * Y * bi := sub_eq_zero.mp (hΦ.injective (h4.trans (map_zero Φ).symm))
    have h6 : Z = a * Z * ai := by
      rw [← h5] at h3; exact (add_right_cancel h3).symm
    refine ⟨Z, mem_lieCentralizer.mpr ⟨L.glLieZero_le hZ, ?_⟩, Y,
      mem_lieCentralizer.mpr ⟨hY, ?_⟩, hXe⟩
    · conv_rhs => rw [h6, mul_assoc, hia, mul_one]
    · conv_rhs => rw [h5, mul_assoc, hib, mul_one]
  refine ⟨isSS_mul_of_commute hab hcss (isSS_algHom Φ hgss),
    isLieAbelian_iff_forall_commute.mpr fun X₁ h₁ X₂ h₂ => ?_⟩
  obtain ⟨Z₁, hZ₁, Y₁, hY₁, rfl⟩ := hsplit X₁ h₁
  obtain ⟨Z₂, hZ₂, Y₂, hY₂, rfl⟩ := hsplit X₂ h₂
  exact ((show Commute Z₁ Z₂ from hcab _ hZ₁ _ hZ₂).add_right
      (hΦ.commute_of_mem_glLie (mem_lieCentralizer.mp hZ₁).1 Y₂)).add_left
    ((hΦ.commute_of_mem_glLie (mem_lieCentralizer.mp hZ₂).1 Y₁).symm.add_right
      ((show Commute Y₁ Y₂ from hgab _ hY₁ _ hY₂).map Φ))

/-- For `g` semisimple, `c ∈ C` is regular if `c · ι g` is regular in `M(F)`. -/
theorem mem_regularSet_glPart_of_mul (hΦ : L.IsLeviMap Φ) {c : ↥L.glPart} {g : ↥d'.G}
    (hg : IsSS F ((g : d'.ambientˣ) : d'.ambient))
    (h : Subgroup.inclusion L.glPart_le c * hΦ.grpHom g ∈ regularSet L.Mamb L.lie) :
    c ∈ regularSet L.glPart L.glLie := by
  obtain ⟨hss, hab⟩ : IsRegularSS L.lie (((c : d.ambientˣ) : d.ambient) *
    Φ ((g : d'.ambientˣ) : d'.ambient)) := h
  rw [isLieAbelian_iff_forall_commute] at hab
  have hcomm := hΦ.commute_of_mem_glPart c.2
  refine ⟨?_, isLieAbelian_iff_forall_commute.mpr fun Z₁ h₁ Z₂ h₂ => ?_⟩
  · have h1 := isSS_mul_of_commute (F := F)
      (c := Φ (((g : d'.ambientˣ)⁻¹ : d'.ambientˣ) : d'.ambient))
      ((hcomm _).mul_left ((Commute.units_inv_right (Commute.refl _)).map Φ)) hss
      (isSS_algHom Φ (isSS_coe_inv hg))
    rwa [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one] at h1
  · have hmem : ∀ Z ∈ lieCentralizer L.glLie ((c : d.ambientˣ) : d.ambient),
        Z ∈ lieCentralizer L.lie (((c : d.ambientˣ) : d.ambient) *
          Φ ((g : d'.ambientˣ) : d'.ambient)) := fun Z hZ => by
      obtain ⟨hZC, hZc⟩ := mem_lieCentralizer.mp hZ
      exact mem_lieCentralizer.mpr ⟨(L.mem_glLie.mp hZC).1,
        ((show Commute _ _ from hZc).mul_left (hΦ.commute_of_mem_glLie hZC _).symm).eq⟩
    exact hab _ (hmem _ h₁) _ (hmem _ h₂)

/-- **The map `C × G̃(F) → M(F)`, `(c, g) ↦ c · ι g`** (Thesis §9.3 (9.3.1)–(9.3.3)). -/
def mulHom (hΦ : L.IsLeviMap Φ) : ↥L.glPart × ↥d'.G →* ↥L.Mamb :=
  MonoidHom.noncommCoprod (Subgroup.inclusion L.glPart_le) hΦ.grpHom fun c _ =>
    Subtype.ext (Units.ext (hΦ.commute_of_mem_glPart c.2 _).eq)

theorem mulHom_apply (hΦ : L.IsLeviMap Φ) (c : ↥L.glPart) (g : ↥d'.G) :
    hΦ.mulHom (c, g) = Subgroup.inclusion L.glPart_le c * hΦ.grpHom g := rfl

theorem continuous_grpHom (hΦ : L.IsLeviMap Φ) : Continuous hΦ.grpHom := by
  have := isTopologicalRing_of_moduleTopology F d.ambient
  have hΦc : Continuous Φ := IsModuleTopology.continuous_of_linearMap Φ.toLinearMap
  exact ((Continuous.units_map Φ.toMonoidHom hΦc).comp continuous_subtypeVal).subtype_mk _

theorem continuous_mulHom (hΦ : L.IsLeviMap Φ) : Continuous hΦ.mulHom :=
  ((continuous_inclusion L.glPart_le).comp _root_.continuous_fst).mul
    (hΦ.continuous_grpHom.comp _root_.continuous_snd)

/-- `M(F) = C · ι(G̃(F))` (`exists_mul_eq`). -/
theorem surjective_mulHom (hΦ : L.IsLeviMap Φ) : Function.Surjective hΦ.mulHom := fun m => by
  obtain ⟨c, hc, g, h⟩ := hΦ.exists_mul_eq m.2
  exact ⟨(⟨c, hc⟩, g), Subtype.ext h.symm⟩

/-- The open mapping theorem for the `σ`-compact group `C × G̃(F)`. -/
theorem isOpenMap_mulHom (hΦ : L.IsLeviMap Φ) : IsOpenMap hΦ.mulHom := by
  have := subgroup_t2Space F d.ambient L.Mamb
  have := subgroup_sigmaCompactSpace_of_isClosed F d.ambient L.glPart L.isClosed_glPart
  have := subgroup_sigmaCompactSpace_of_isClosed F d'.ambient d'.G d'.isClosed_G
  have : BaireSpace ↥L.Mamb := BaireSpace.of_t2Space_locallyCompactSpace
  exact hΦ.mulHom.isOpenMap_of_sigmaCompact hΦ.surjective_mulHom hΦ.continuous_mulHom

/-- **The projection `σ^∞ → σ̃^∞`**: the adjoint of an isometric `G̃(F)`-embedding `T : σ̃ → σ ∘ ι`
maps smooth vectors to smooth vectors, is `G̃(F)`-equivariant, and is nonzero on `σ^∞`, which is
dense. -/
theorem exists_smoothRep_projection (hΦ : L.IsLeviMap Φ) {σ : UnitaryRep ↥L.Mamb}
    {σ' : UnitaryRep ↥d'.G} (hσ' : σ'.IsIrreducible)
    (T : σ'.H →ₗᵢ[ℂ] σ.H) (hT : ∀ g v, T (σ'.ρ g v) = σ.ρ (hΦ.grpHom g) (T v)) :
    ∃ P : ↥(smoothVectors σ) →ₗ[ℂ] ↥(smoothVectors σ'), P ≠ 0 ∧
      ∀ g v, P (smoothRep σ (hΦ.grpHom g) v) = smoothRep σ' g (P v) := by
  set A : σ.H →L[ℂ] σ'.H := ContinuousLinearMap.adjoint T.toContinuousLinearMap
  have hA : ∀ x v, inner ℂ (A x) v = inner ℂ x (T v) := fun x v =>
    ContinuousLinearMap.adjoint_inner_left _ v x
  have hAρ : ∀ g x, A (σ.ρ (hΦ.grpHom g) x) = σ'.ρ g (A x) := fun g x => by
    refine ext_inner_right ℂ fun v => ?_
    obtain ⟨w, rfl⟩ : ∃ w, σ'.ρ g w = v := ⟨σ'.ρ g⁻¹ v, by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl⟩
    rw [hA, hT]
    exact (σ.isUnitary.inner_map_map _ _ _).trans
      ((hA x w).symm.trans (σ'.isUnitary.inner_map_map _ _ _).symm)
  have hAs : ∀ x ∈ smoothVectors σ, A x ∈ smoothVectors σ' := fun x hx => by
    obtain ⟨U, hU, hUx⟩ := (mem_smoothVectors_iff σ).1 hx
    refine (mem_smoothVectors_iff σ').2 ⟨U.comap hΦ.grpHom, hU.preimage hΦ.continuous_grpHom,
      fun u hu => ?_⟩
    rw [← hAρ, hUx _ hu]
  refine ⟨(A.toLinearMap ∘ₗ (smoothVectors σ).subtype).codRestrict _ fun x => hAs x x.2,
    fun h0 => ?_, fun g v => Subtype.ext (hAρ g v)⟩
  have := subgroup_t2Space F d.ambient L.Mamb
  have := totallyDisconnectedSpace_subgroup F d.ambient L.Mamb
  have hdense : Dense (smoothVectors σ : Set σ.H) := σ.dense_smoothVectors fun N hN => by
    obtain ⟨K, hKo, -, hKN⟩ := exists_compactOpenSubgroup_subset N hN
    exact ⟨K, hKo, hKN⟩
  have hA0 : (A : σ.H → σ'.H) = fun _ => 0 := A.continuous.ext_on hdense continuous_const
    fun x hx => congrArg Subtype.val (LinearMap.congr_fun h0 ⟨x, hx⟩)
  have := hσ'.1
  obtain ⟨v, hv⟩ := exists_ne (0 : σ'.H)
  refine hv (T.injective ?_)
  rw [map_zero, ← inner_self_eq_zero (𝕜 := ℂ), ← hA, hA0, inner_zero_left]

/-- **The character of an irreducible unitary representation of `M(F)` containing `σ̃` along `ι` is
a product**: `σ^∞` pulled back along `(c, g) ↦ c · ι g` is `ρ_C ⊠ σ̃^∞` for an irreducible
admissible representation `ρ_C` of the `GL`-part `C`, and `θ_σ(c · ι g) = θ_{ρ_C}(c) θ_{σ̃}(g)` on
regular elements, whenever the character of `ρ_C` is given by a function continuous on the regular
set.  Here `C` is `L^{GL}` enlarged by the centre `F^× × F^×`, so `ρ_C` is `ω_{σ̃} ⊠ (σ^{GL})^∞`
with `ω_{σ̃}` the central character of `σ̃` on `F^× × F^×` and `σ^{GL}` the factor in the proof of
Thesis Proposition 7.4.1 (i).

Proof: `σ^∞` pulled back to `C × G̃(F)` along `(c, g) ↦ c · ι g` is irreducible admissible, hence
`ρ_C ⊠ ρ̃` (`flath_tensor_decomposition`), with `ρ̃ ≅ σ̃^∞` by projecting the embedding of `σ̃` to
the second factor; at a regular element both characters are the traces of `e_K ρ(x)` for small `K`,
which are multiplicative. -/
theorem characterOn_levi_eq_mul (hΦ : L.IsLeviMap Φ) (σ : UnitaryRep ↥L.Mamb)
    (σ' : UnitaryRep ↥d'.G) (hσ : σ.IsIrreducible) (hσ' : σ'.IsIrreducible)
    (T : σ'.H →ₗᵢ[ℂ] σ.H) (hT : ∀ g v, T (σ'.ρ g v) = σ.ρ (hΦ.grpHom g) (T v)) :
    ∃ (VC : Type) (_ : AddCommGroup VC) (_ : Module ℂ VC) (ρC : Representation ℂ ↥L.glPart VC),
      ρC.IsIrreducible ∧ ρC.IsAdmissible ∧
      Nonempty (Representation.Equiv ((smoothRep σ).comp hΦ.mulHom)
        (ρC.externalTensor (smoothRep σ'))) ∧
      ((∃ θC, ρC.IsCharacterOf θC ∧ ContinuousOn θC (regularSet L.glPart L.glLie)) →
        ∀ c ∈ regularSet L.glPart L.glLie, ∀ g ∈ regularSet d'.G d'.lie,
          characterOn σ (regularSet L.Mamb L.lie)
              (Subgroup.inclusion L.glPart_le c * hΦ.grpHom g) =
            ρC.characterOn (regularSet L.glPart L.glLie) c * charG d' σ' g) := by
  have := subgroup_t2Space F d.ambient L.Mamb
  have := subgroup_t2Space F d.ambient L.glPart
  have := subgroup_t2Space F d'.ambient d'.G
  have := totallyDisconnectedSpace_subgroup F d.ambient L.glPart
  have := totallyDisconnectedSpace_subgroup F d'.ambient d'.G
  have hpc := hΦ.continuous_mulHom
  have hpo := hΦ.isOpenMap_mulHom
  obtain ⟨hirr, hadm⟩ := L.smoothRep_isIrreducible_isAdmissible_Mamb hσ
  obtain ⟨hirr', hadm'⟩ := smoothRep_isIrreducible_isAdmissible d' hσ'
  -- Flath's theorem on `C × G̃(F)`
  obtain ⟨VC, V₂, _, _, _, _, ρC, ρ₂, hC, hCa, h₂, h₂a, ⟨e⟩⟩ := flath_tensor_decomposition
    ((smoothRep σ).comp hΦ.mulHom)
    ((MonoidHom.isIrreducible_comp_surjective_iff _ hΦ.surjective_mulHom _).mpr hirr)
    (hadm.comp_of_isOpenMap hpc hpo)
  -- the second factor is `σ̃^∞`
  obtain ⟨P, hP0, hP⟩ := hΦ.exists_smoothRep_projection hσ' T hT
  obtain ⟨e₂⟩ : Nonempty (ρ₂.Equiv (smoothRep σ')) := by
    refine nonempty_equiv_of_externalTensor_ne_zero (ρ₁ := ρC) h₂ hirr'
      (B := P ∘ₗ e.symm.toLinearEquiv.toLinearMap) (fun h => hP0 ?_) fun g x => ?_
    · refine LinearMap.ext fun v => ?_
      have := LinearMap.congr_fun h (e v)
      rwa [LinearMap.comp_apply, show e.symm.toLinearEquiv.toLinearMap (e v) = v from
        e.toLinearEquiv.symm_apply_apply v] at this
    · have h1 : e.symm (ρC.externalTensor ρ₂ (1, g) x) =
          smoothRep σ (hΦ.mulHom (1, g)) (e.symm x) :=
        e.symm.toIntertwiningMap.isIntertwining _ _ (1, g) x
      have h2 : hΦ.mulHom (1, g) = hΦ.grpHom g := by rw [mulHom_apply, map_one, one_mul]
      rw [h2] at h1
      exact (congrArg P h1).trans (hP g _)
  refine ⟨VC, _, _, ρC, hC, hCa,
    ⟨e.trans ((Representation.Equiv.refl ρC).externalTensor e₂)⟩, fun hθC c hc g hg => ?_⟩
  obtain ⟨hθ₁, hc₁⟩ := Representation.characterOn_spec hθC
  obtain ⟨hθ, hcM⟩ := Representation.characterOn_spec
    (hc_character_exists_admissible_levi d L (smoothRep σ) hirr hadm)
  obtain ⟨hθ', hc'⟩ := hc_character_of_isIrreducible d' σ' hσ'
  rw [← isCharacterOf_smoothRep] at hθ'
  have hreg := hΦ.mul_grpHom_mem_regularSet hc hg
  have hnhds := L.regularSet_Mamb_mem_nhds hreg
  -- `C_reg` is a neighbourhood of `c`: `c' ↦ c' · ι g` is continuous
  have hnC : regularSet L.glPart L.glLie ∈ 𝓝 c := by
    have hcont : Continuous fun c' : ↥L.glPart =>
        Subgroup.inclusion L.glPart_le c' * hΦ.grpHom g :=
      (continuous_inclusion L.glPart_le).mul continuous_const
    filter_upwards [hcont.continuousAt.preimage_mem_nhds hnhds] with c' h
    exact hΦ.mem_regularSet_glPart_of_mul hg.1 h
  rw [← characterOn_smoothRep, charG_eq_characterOn]
  exact character_eq_mul_of_equiv_externalTensor exists_compactOpenSubgroup_subset
    exists_compactOpenSubgroup_subset hpc hpo hadm hCa h₂a e hθ hθ₁ (e₂.isCharacterOf hθ')
    (hcM.continuousAt hnhds) (hc₁.continuousAt hnC)
    (hc'.continuousAt ((hc_regularSet_open_conull d').1.mem_nhds hg))

end IsLeviMap

/-- **A Levi embedding `ι : G̃(F) → P/U` comes from an algebra map** (Thesis §5.1.2, §9.3
(9.3.1)–(9.3.3)): there are a flag Levi datum `L` with the given flags and a Levi map `Φ` such that
`ι` is `Φ` on `G̃(F)` followed by `M(F) ≃ P/U`. -/
theorem _root_.GSpinGGP.GGPData.IsLeviEmbedding.exists_isLeviMap {FW : IsotropicFlag d.QW}
    {FV : IsotropicFlag d.QV} {ι : ↥d'.G →* d.LeviQuot FW FV}
    (hι : d.IsLeviEmbedding FW FV d' ι) :
    ∃ (L : d.FlagLeviDatum) (hW : L.FW = FW) (hV : L.FV = FV) (Φ : d'.ambient →ₐ[F] d.ambient)
      (hΦ : L.IsLeviMap Φ), ∀ g, hW ▸ hV ▸ L.equivLeviQuot (hΦ.grpHom g) = ι g := by
  have fW : finrank F (Fin d'.m → F) = d'.m := finrank_fin_fun F
  have fV : finrank F d'.V = d'.m + (2 * d'.r + 1) := by
    rw [finrank_prod, finrank_fin_fun, finrank_fin_fun]
  rcases hι with ⟨jW, jV, hjW, hjV, hdW, hdV, hg⟩ | ⟨jW, jV, hjW, hjV, hdW, hdV, hg⟩
  · obtain ⟨L, rfl, rfl, hW0, hV0⟩ := exists_flagLeviDatum_wtSpan_zero d'.nondeg d'.nondeg_QV
      jW jV hjW hjV (by omega) (by omega)
    refine ⟨L, rfl, rfl, _, Or.inl ⟨jW, jV, hW0, hV0, rfl⟩, fun g => ?_⟩
    obtain ⟨p, hp, hιg⟩ := hg g
    exact (L.equivLeviQuot_apply _ p (by rw [hp]; exact Units.ext rfl)).trans hιg.symm
  · obtain ⟨L, rfl, rfl, hW0, hV0⟩ := exists_flagLeviDatum_wtSpan_zero d'.nondeg_QV d'.nondeg
      jW jV hjW hjV (by omega) (by omega)
    refine ⟨L, rfl, rfl, _, Or.inr ⟨jW, jV, hW0, hV0, rfl⟩, fun g => ?_⟩
    obtain ⟨p, hp, hιg⟩ := hg g
    exact (L.equivLeviQuot_apply _ p (by rw [hp]; exact Units.ext rfl)).trans hιg.symm

end GSpinGGP.GGPData.FlagLeviDatum
