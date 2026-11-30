/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.CThetaTransport
import GSpinGGP.TraceFormula.HypPlaneQuot
import GSpinGGP.TraceFormula.SOVGermUnique
import GSpinGGP.TraceFormula.HypPlaneSliceNbhd

/-!
# The slice `0 ⊕ so_Cliff(V)` and `(SO(V), so(V))`

The slice `𝔰 = {Y ∈ 𝔤⁰ : Y_W = 0} = 0 ⊕ so_Cliff(V)` of `𝔤⁰` (`lieSliceV`) with the group `G(F)`
acting by conjugation is isomorphic, as descent data at `1`, to `(SO(V), so(V))` with the form
`b_V(c ·, ·)`, `c = 2^{dim V}/4` (`sliceVCentralizerIso`): the map is `Y ↦ ad_V(Y_V)` on Lie
algebras and `g ↦ P(g_V)` (`toSOV`) on groups.  No hypothesis on `W` is needed except for the
surjectivity of `G(F) → SO(V)(F)`, which holds in general (`toSOV_surjective`).
-/

noncomputable section

open MeasureTheory Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-- **The slice `0 ⊕ so_Cliff(V)` of `𝔤⁰`**: the elements of `𝔤⁰ = so_Cliff(W) ⊕ so_Cliff(V)` with
zero `W`-component. -/
def lieSliceV : LieSubalgebra F d.ambient where
  carrier := {Y | Y ∈ d.lie0 ∧ Y.1 = 0}
  add_mem' := fun {X Y} hX hY => ⟨d.lie0.add_mem hX.1 hY.1, by
    show X.1 + Y.1 = 0; rw [hX.2, hY.2, add_zero]⟩
  zero_mem' := ⟨d.lie0.zero_mem, rfl⟩
  smul_mem' := fun c {X} hX => ⟨d.lie0.smul_mem c hX.1, by
    show c • X.1 = 0; rw [hX.2, smul_zero]⟩
  lie_mem' := fun {X Y} hX hY => ⟨by rw [Ring.lie_def]; exact d.lie0_lie_mem hX.1 hY.1, by
    rw [Ring.lie_def]; show X.1 * Y.1 - Y.1 * X.1 = 0; rw [hX.2, hY.2, mul_zero, sub_self]⟩

theorem mem_lieSliceV {Y : d.ambient} : Y ∈ d.lieSliceV ↔ Y ∈ d.lieZero ∧ Y.1 = 0 := Iff.rfl

theorem lieSliceV_le_lieZero : d.lieSliceV ≤ d.lieZero := fun _ h => h.1

/-- On the slice, `ad Y = (0, ad_V Y_V)`. -/
theorem toSOLin_of_mem_lieSliceV {Y : d.ambient} (hY : Y ∈ d.lieSliceV) :
    d.toSOLin Y = d.luoOf.pair 0 (adV d.QV Y.2) := by
  refine Prod.ext ?_ rfl
  show adV d.QW Y.1 = 0
  rw [hY.2, map_zero]

/-- `Y ↦ ad_V(Y_V)`, `C(W) × C(V) → End V`. -/
def sliceVLin : d.ambient →ₗ[F] d.luoOf.EndV :=
  (d.luoOf.sndA.toLinearMap ∘ₗ d.toSOLin : d.ambient →ₗ[F] Module.End F d.luoOf.V)

theorem sliceVLin_apply (Y : d.ambient) : d.sliceVLin Y = adV d.QV Y.2 := rfl

/-- `Y ↦ ad_V(Y_V)` is a bijection of the slice onto `so(V)`. -/
theorem sliceVLin_mem_soV {Y : d.ambient} (hY : Y ∈ d.lieSliceV) : d.sliceVLin Y ∈ d.luoOf.soV :=
  adV_mem_skewAdjoint hY.1.2.1

theorem eq_of_sliceVLin_eq {Y Z : d.ambient} (hY : Y ∈ d.lieSliceV) (hZ : Z ∈ d.lieSliceV)
    (h : d.sliceVLin Y = d.sliceVLin Z) : Y = Z := by
  refine d.eq_of_toSOLin_eq hY.1 hZ.1 ?_
  rw [d.toSOLin_of_mem_lieSliceV hY, d.toSOLin_of_mem_lieSliceV hZ]
  exact congrArg _ h

/-- `σ(M) = ad⁻¹(0, M)` lies in the slice and `ad_V σ(M)_V = M`. -/
theorem toSO_symm_pair_zero_mem_lieSliceV (M : ↥d.luoOf.soV) :
    ((d.toSO.symm ⟨_, d.pair_zero_mem_lie M⟩ : ↥d.lieZero) : d.ambient) ∈ d.lieSliceV :=
  ⟨(d.toSO.symm ⟨_, d.pair_zero_mem_lie M⟩).2, d.fst_toSO_symm_pair_zero M⟩

theorem sliceVLin_toSO_symm_pair_zero (M : ↥d.luoOf.soV) :
    d.sliceVLin ((d.toSO.symm ⟨_, d.pair_zero_mem_lie M⟩ : ↥d.lieZero) : d.ambient) =
      (M : d.luoOf.EndV) := by
  have h := d.toSOLin_toSO_symm ⟨_, d.pair_zero_mem_lie M⟩
  exact congrArg Prod.snd h

/-- On the slice, `Y` and `Z` commute iff `ad_V Y_V` and `ad_V Z_V` do. -/
theorem commute_iff_sliceVLin {Y Z : d.ambient} (hY : Y ∈ d.lieSliceV) (hZ : Z ∈ d.lieSliceV) :
    Y * Z = Z * Y ↔ d.sliceVLin Y * d.sliceVLin Z = d.sliceVLin Z * d.sliceVLin Y := by
  rw [d.commute_iff_toSOLin hY.1 hZ.1, d.toSOLin_of_mem_lieSliceV hY,
    d.toSOLin_of_mem_lieSliceV hZ]
  constructor
  · intro h; exact congrArg Prod.snd h
  · intro h
    refine Prod.ext ?_ h
    show (0 : Module.End F d.luoOf.W) * 0 = 0 * 0
    rfl

theorem isNilpotent_sliceVLin_iff {Y : d.ambient} (hY : Y ∈ d.lieSliceV) :
    IsNilpotent (d.sliceVLin Y) ↔ IsNilpotent Y := by
  rw [← d.isNilpotent_toSOLin_iff hY.1, d.toSOLin_of_mem_lieSliceV hY]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, Prod.ext ?_ ?_⟩
    · exact zero_pow (Nat.succ_ne_zero n)
    · show (adV d.QV Y.2) ^ (n + 1) = 0
      rw [pow_succ, show (adV d.QV Y.2) ^ n = 0 from hn, zero_mul]
  · intro h; exact h.map d.luoOf.sndA

theorem isSS_sliceVLin_iff {Y : d.ambient} (hY : Y ∈ d.lieSliceV) :
    IsSS F (d.sliceVLin Y) ↔ IsSS F Y := by
  rw [← d.isSS_toSOLin_iff hY.1, d.toSOLin_of_mem_lieSliceV hY]
  refine ⟨fun h => isSS_prod (isSS_zero F) h, fun h => ?_⟩
  have := isSS_algHom d.luoOf.sndA h
  exact this

/-- `ad_V` maps the regular semisimple elements of the slice onto those of `so(V)`. -/
theorem isRegularSS_sliceVLin_iff {Y : d.ambient} (hY : Y ∈ d.lieSliceV) :
    IsRegularSS d.luoOf.soV (d.sliceVLin Y) ↔ IsRegularSS d.lieSliceV Y := by
  refine and_congr (d.isSS_sliceVLin_iff hY) ?_
  rw [isLieAbelian_iff_forall_commute, isLieAbelian_iff_forall_commute]
  constructor
  · intro hab Z₁ m₁ Z₂ m₂
    obtain ⟨h₁, c₁⟩ := mem_lieCentralizer.mp m₁
    obtain ⟨h₂, c₂⟩ := mem_lieCentralizer.mp m₂
    refine (d.commute_iff_sliceVLin h₁ h₂).mpr (hab _ ?_ _ ?_)
    · exact mem_lieCentralizer.mpr ⟨d.sliceVLin_mem_soV h₁,
        (d.commute_iff_sliceVLin hY h₁).mp c₁⟩
    · exact mem_lieCentralizer.mpr ⟨d.sliceVLin_mem_soV h₂,
        (d.commute_iff_sliceVLin hY h₂).mp c₂⟩
  · intro hab M₁ m₁ M₂ m₂
    obtain ⟨h₁, c₁⟩ := mem_lieCentralizer.mp m₁
    obtain ⟨h₂, c₂⟩ := mem_lieCentralizer.mp m₂
    set σ₁ := ((d.toSO.symm ⟨_, d.pair_zero_mem_lie ⟨M₁, h₁⟩⟩ : ↥d.lieZero) : d.ambient)
    set σ₂ := ((d.toSO.symm ⟨_, d.pair_zero_mem_lie ⟨M₂, h₂⟩⟩ : ↥d.lieZero) : d.ambient)
    have hs₁ := d.toSO_symm_pair_zero_mem_lieSliceV ⟨M₁, h₁⟩
    have hs₂ := d.toSO_symm_pair_zero_mem_lieSliceV ⟨M₂, h₂⟩
    have e₁ : d.sliceVLin σ₁ = M₁ := d.sliceVLin_toSO_symm_pair_zero ⟨M₁, h₁⟩
    have e₂ : d.sliceVLin σ₂ = M₂ := d.sliceVLin_toSO_symm_pair_zero ⟨M₂, h₂⟩
    have k₁ : σ₁ ∈ lieCentralizer d.lieSliceV Y := mem_lieCentralizer.mpr ⟨hs₁,
      (d.commute_iff_sliceVLin hY hs₁).mpr (by rw [e₁]; exact c₁)⟩
    have k₂ : σ₂ ∈ lieCentralizer d.lieSliceV Y := mem_lieCentralizer.mpr ⟨hs₂,
      (d.commute_iff_sliceVLin hY hs₂).mpr (by rw [e₂]; exact c₂)⟩
    have := (d.commute_iff_sliceVLin hs₁ hs₂).mp (hab _ k₁ _ k₂)
    rw [e₁, e₂] at this
    exact this

end GGPData

namespace LuoDatum

/-- The central unit `c · 1` of `End V`, `c ≠ 0`. -/
def scalarUnitV (L : LuoDatum F) {c : F} (hc : c ≠ 0) : L.EndVˣ :=
  Units.map (algebraMap F L.EndV).toMonoidHom (Units.mk0 c hc)

theorem coe_scalarUnitV (L : LuoDatum F) {c : F} (hc : c ≠ 0) :
    (L.scalarUnitV hc : L.EndV) = algebraMap F L.EndV c := rfl

theorem scalarUnitV_central (L : LuoDatum F) {c : F} (hc : c ≠ 0) (a : L.EndV) :
    (L.scalarUnitV hc : L.EndV) * a = a * (L.scalarUnitV hc : L.EndV) :=
  Algebra.commutes c a

end LuoDatum

namespace GGPData

variable (d : GGPData F)

/-- **`bilin` on the slice is `b_V(c ·, ·)`**, `c = 2^{dim V}/4` (`scaleForm_traceForm_toSOLin`). -/
theorem scaleForm_bV_sliceVLin {Y Z : d.ambient} (hY : Y ∈ d.lieSliceV) (hZ : Z ∈ d.lieSliceV) :
    scaleForm d.luoOf.bV (d.luoOf.scalarUnitV (formConst_ne_zero (Module.finrank F d.V)) :
      d.luoOf.EndV) (d.sliceVLin Y) (d.sliceVLin Z) = d.bilin Y Z := by
  rw [← d.scaleForm_traceForm_toSOLin hY.1 hZ.1, scaleForm_apply, scaleForm_apply,
    LuoDatum.traceForm_scalarUnit_mul, d.toSOLin_of_mem_lieSliceV hY,
    d.toSOLin_of_mem_lieSliceV hZ]
  change ⅟(2 : F) • LinearMap.trace F d.luoOf.V
      (algebraMap F (Module.End F d.luoOf.V) (formConst (Module.finrank F d.V)) *
        d.luoOf.asV (d.sliceVLin Y) * d.luoOf.asV (d.sliceVLin Z)) =
    ⅟(2 : F) * (formConst (Module.finrank F (Fin d.m → F)) *
      LinearMap.trace F d.luoOf.W ((0 : Module.End F d.luoOf.W) * 0) +
      formConst (Module.finrank F d.V) * LinearMap.trace F d.luoOf.V
        (d.luoOf.asV (d.sliceVLin Y) * d.luoOf.asV (d.sliceVLin Z)))
  rw [mul_zero, map_zero, mul_zero, zero_add, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, smul_mul_assoc, map_smul, smul_eq_mul, smul_eq_mul]

open Classical in
/-- `u ↦ P(u_V)` on `G(F)` (`toSOV`), extended by `1`. -/
def toSOVFun (u : d.ambientˣ) : d.luoOf.EndVˣ :=
  if h : u ∈ d.G then ((d.toSOV ⟨u, h⟩ : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) else 1

theorem toSOVFun_of_mem {u : d.ambientˣ} (h : u ∈ d.G) :
    d.toSOVFun u = ((d.toSOV ⟨u, h⟩ : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) := by
  simp [toSOVFun, h]

/-- `ad_V((g Y g⁻¹)_V) = P(g_V) ad_V(Y_V) P(g_V)⁻¹` (`toSOLin_conj`, second component). -/
theorem sliceVLin_conj (g : ↥d.G) {Y : d.ambient} (hY : Y ∈ d.lie) :
    d.sliceVLin (((g : d.ambientˣ) : d.ambient) * Y *
        (((g : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient)) =
      (((d.toSOV g : ↥d.luoOf.SOV) : d.luoOf.EndVˣ) : d.luoOf.EndV) * d.sliceVLin Y *
        ((((d.toSOV g : ↥d.luoOf.SOV) : d.luoOf.EndVˣ)⁻¹ : d.luoOf.EndVˣ) : d.luoOf.EndV) := by
  have h := congrArg d.luoOf.sndA (d.toSOLin_conj g hY)
  rw [map_mul d.luoOf.sndA, map_mul d.luoOf.sndA] at h
  exact h

/-- **The slice and `(SO(V), so(V))` are isomorphic descent data at `1`**, for the form
`b_V(c ·, ·)` on `so(V)`, `c = 2^{dim V}/4` (`scaleForm_bV_sliceVLin`): `Y ↦ ad_V(Y_V)` on Lie
algebras and `g ↦ P(g_V)` (`toSOV`, onto) on groups. -/
def sliceVCentralizerIso :
    CentralizerIso d.G d.lieSliceV d.bilin d.luoOf.SOV d.luoOf.soV
      (scaleForm d.luoOf.bV (d.luoOf.scalarUnitV (formConst_ne_zero (Module.finrank F d.V)) :
        d.luoOf.EndV)) 1 1 where
  lin := d.sliceVLin
  bijOn := by
    refine ⟨fun Y hY => ?_, fun Y hY Z hZ h => ?_, fun M hM => ?_⟩
    · simp only [SetLike.mem_coe, mem_lieCentralizer_units_one] at hY ⊢
      exact d.sliceVLin_mem_soV hY
    · simp only [SetLike.mem_coe, mem_lieCentralizer_units_one] at hY hZ
      exact d.eq_of_sliceVLin_eq hY hZ h
    · simp only [SetLike.mem_coe, mem_lieCentralizer_units_one] at hM
      refine ⟨_, ?_, d.sliceVLin_toSO_symm_pair_zero ⟨M, hM⟩⟩
      simp only [SetLike.mem_coe, mem_lieCentralizer_units_one]
      exact d.toSO_symm_pair_zero_mem_lieSliceV ⟨M, hM⟩
  map_commutator := fun X hX Y hY => by
    rw [mem_lieCentralizer_units_one] at hX hY
    have h := congrArg d.luoOf.sndA (d.toSOLin_commutator hX.1 hY.1)
    rw [map_sub d.luoOf.sndA, map_mul d.luoOf.sndA, map_mul d.luoOf.sndA] at h
    exact h
  map_bilin := fun X hX Y hY => by
    rw [mem_lieCentralizer_units_one] at hX hY
    exact d.scaleForm_bV_sliceVLin hX hY
  isNilpotent_iff := fun X hX => by
    rw [mem_lieCentralizer_units_one] at hX
    exact d.isNilpotent_sliceVLin_iff hX
  isRegularSS_iff := fun X hX => by
    rw [mem_lieCentralizer_units_one] at hX
    rw [Units.val_one, Units.val_one, lieCentralizer_one, lieCentralizer_one]
    exact d.isRegularSS_sliceVLin_iff hX
  map_orbitMap := by
    have := isTopologicalRing_of_moduleTopology F d.ambient
    have hP : ∀ᶠ Y in 𝓝 (0 : d.ambient), Y ∈ d.lie → ∃ g : ↥d.G,
        ((g : d.ambientˣ) : d.ambient) = expA F Y ∧
          ((d.toGbarU g : d.luoOf.Ambˣ) : d.luoOf.Amb) = expA F (d.toSOLin Y) := by
      filter_upwards [eventually_expA_mem_G d, d.eventually_toGbarU_eq_expA_toSOLin]
        with Y h1 h2 hY
      obtain ⟨g, hg⟩ := h1 hY
      exact ⟨g, hg, h2 hY g hg⟩
    have hQ : ∀ᶠ Y in 𝓝 (0 : d.ambient), ∀ g : ↥d.G,
        ((g : d.ambientˣ) : d.ambient) = expA F (-Y) → -Y ∈ d.lie →
          ((d.toGbarU g : d.luoOf.Ambˣ) : d.luoOf.Amb) = expA F (d.toSOLin (-Y)) :=
      (continuous_neg.tendsto' (0 : d.ambient) 0 neg_zero).eventually
        ((d.eventually_toGbarU_eq_expA_toSOLin).mono fun Y h g hg hY => h hY g hg)
    have hcont : Continuous d.toSOLin := IsModuleTopology.continuous_of_linearMap d.toSOLin
    have hS0 := eventually_map_expA (F := F) (A := d.luoOf.Amb) d.luoOf.sndA.toLinearMap
      (fun X n => map_pow d.luoOf.sndA X n)
    have hS : ∀ᶠ Y in 𝓝 (0 : d.ambient),
        d.luoOf.sndA (expA F (d.toSOLin Y)) = expA F (d.luoOf.sndA (d.toSOLin Y)) :=
      (hcont.tendsto' (0 : d.ambient) 0 (map_zero _)).eventually hS0
    have hS' : ∀ᶠ Y in 𝓝 (0 : d.ambient),
        d.luoOf.sndA (expA F (d.toSOLin (-Y))) = expA F (d.luoOf.sndA (d.toSOLin (-Y))) :=
      (continuous_neg.tendsto' (0 : d.ambient) 0 neg_zero).eventually hS
    obtain ⟨Ui, hUi, hinv⟩ := expA_mul_expA_neg F (A := d.ambient)
    refine ⟨_, hP.and (hQ.and (hS.and (hS'.and hUi))), fun X hX Y hY hYU => ?_⟩
    rw [mem_lieCentralizer_units_one] at hX hY
    obtain ⟨hYP, hYQ, hYS, hYS', hYi⟩ := hYU
    obtain ⟨g, hg, hgP⟩ := hYP (d.lieZero_le_lie hY.1)
    have hgi : (((g : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) = expA F (-Y) :=
      Units.inv_eq_of_mul_eq_one_right (by rw [hg]; exact hinv Y hYi)
    have hPi : (((d.toGbarU g)⁻¹ : d.luoOf.Ambˣ) : d.luoOf.Amb) = expA F (d.toSOLin (-Y)) := by
      rw [← map_inv]
      exact hYQ g⁻¹ hgi (neg_mem (d.lieZero_le_lie hY.1))
    unfold orbitMap
    rw [← hg, ← hgi]
    have h := congrArg d.luoOf.sndA (d.toSOLin_conj g (d.lieZero_le_lie hX.1))
    rw [hgP, hPi, map_mul d.luoOf.sndA, map_mul d.luoOf.sndA, hYS, hYS', map_neg, map_neg] at h
    exact h
  grp := d.toSOVFun
  grp_mapsTo := fun u hu => by
    rw [SetLike.mem_coe, grpCentralizer_one] at hu ⊢
    rw [d.toSOVFun_of_mem hu]
    exact (d.toSOV ⟨u, hu⟩).2
  grp_surjOn := fun v hv => by
    rw [SetLike.mem_coe, grpCentralizer_one] at hv
    obtain ⟨g, hg⟩ := d.toSOV_surjective ⟨v, hv⟩
    refine ⟨(g : d.ambientˣ), ?_, ?_⟩
    · rw [SetLike.mem_coe, grpCentralizer_one]; exact g.2
    · rw [d.toSOVFun_of_mem g.2]
      exact congrArg Subtype.val hg
  map_conj := fun g hg Y hY => by
    rw [grpCentralizer_one] at hg
    rw [mem_lieCentralizer_units_one] at hY
    rw [d.toSOVFun_of_mem hg]
    exact d.sliceVLin_conj ⟨g, hg⟩ (d.lieZero_le_lie hY.1)

end GGPData

end GSpinGGP
