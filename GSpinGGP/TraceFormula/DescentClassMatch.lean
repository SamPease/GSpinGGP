/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DescentConjugation
import GSpinGGP.TraceFormula.TorusSliceExp
import GSpinGGP.TraceFormula.ParIndClass

/-!
# Class matching and exact weight identity for semisimple descent

Group-theoretic matching of `Γ`-torus classes and Weyl weights for the semisimple descent of
`m_{geom,s}` (Thesis Prop 12.1.1(i); BP Astérisque 418, §11.2, (11.2.10)–(11.2.11);
Waldspurger 2010, §§7–8):

* **Uniqueness and density near `1`**: `eq_and_eq_of_map_fixMap_sup_eq` recovers `(T', S)` from
  `μ(T') ⊔ S`; `exists_isGammaElt_torusOf_eq_mem_nhds_one` shows every `Γ`-torus meets every
  neighbourhood of `1` in its regular set `T_♮`; hence `μ(T') ⊔ S` is always a `Γ`-torus of `d`
  (`exists_isGammaElt_fixMap_mul_sup`).
* **`T_x`-classes and finiteness**: `TxGammaTorus`, `TxGammaClass`, `txWeylCard`,
  `finite_conj_in_torusOf`, `finite_txGammaClass`, `finite_txWeylQuot`.
* **Class map and `C_x`-action**: `descentClassMap : GammaClass d' × TxGammaClass d x U →
  GammaClass d`, the twist automorphism `pmTwist` of `GSpin(W'_x)` by `N^±(x)`, and the induced
  action `pmAct` of `C_x = N^±(x)/Z(x)` preserving fibres and Weyl cardinalities.
* **Exact weight identity**: for every `c ∈ GammaClass d` and `q ∈ T/A` with `out q ∈ T_♮` and
  `diag (out q) ∈ Ω`, an explicit bijection
  `C_x × W'(T'_1) × W_{T_x}(S_1) ≃ {(p, w) ∈ F_c × W(T) | q ∈ P(w, p)}`
  (`equiv_pmQuot_prod_weyl_of_mem_descentPiece`), yielding the pointwise partition-of-unity identity
  `sum_weight_descentPiece_eq_one` with exact constant `|C_x|⁻¹`.
-/

noncomputable section

open MeasureTheory Topology Filter Module CliffordAlgebra QuadraticMap
open scoped TensorProduct

namespace GSpinGGP

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ## 1. Uniqueness of `μ(T') ⊔ S` and `Γ`-elements near `1` -/

section SupUniq

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- **Uniqueness of the factors in `μ(T') ⊔ S`**: if `T'₁, T'₂` and `S₁, S₂ ≤ T_x` contain the
scalars, then `μ(T'₁) ⊔ S₁ = μ(T'₂) ⊔ S₂ ↔ T'₁ = T'₂ ∧ S₁ = S₂` (`mem_of_fixMap_mul_mem_sup`). -/
theorem eq_and_eq_of_map_fixMap_sup_eq
    {T'₁ T'₂ : Subgroup ↥(GSpin (d.restrictFix x hx).QW)}
    (hT'₁ : ∀ c : Fˣ, scalarGSpin (d.restrictFix x hx).QW c ∈ T'₁)
    (hT'₂ : ∀ c : Fˣ, scalarGSpin (d.restrictFix x hx).QW c ∈ T'₂)
    {S₁ S₂ : Subgroup ↥(GSpin d.QW)} (hS₁ : S₁ ≤ d.torusOf x) (hS₂ : S₂ ≤ d.torusOf x)
    (hS₁sc : ∀ c : Fˣ, scalarGSpin d.QW c ∈ S₁) (hS₂sc : ∀ c : Fˣ, scalarGSpin d.QW c ∈ S₂) :
    T'₁.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S₁ =
        T'₂.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S₂ ↔
      T'₁ = T'₂ ∧ S₁ = S₂ := by
  set μ := GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg
  refine ⟨fun heq => ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  · intro a ha
    have hmem : μ a * 1 ∈ T'₂.map μ ⊔ S₂ := by
      rw [mul_one, ← heq]; exact Subgroup.mem_sup_left ⟨a, ha, rfl⟩
    exact (d.mem_of_fixMap_mul_mem_sup hx hT'₂ hS₂ hS₂sc (d.torusOf x).one_mem hmem).1
  · intro a ha
    have hmem : μ a * 1 ∈ T'₁.map μ ⊔ S₁ := by
      rw [mul_one, heq]; exact Subgroup.mem_sup_left ⟨a, ha, rfl⟩
    exact (d.mem_of_fixMap_mul_mem_sup hx hT'₁ hS₁ hS₁sc (d.torusOf x).one_mem hmem).1
  · intro b hb
    have hmem : μ 1 * b ∈ T'₂.map μ ⊔ S₂ := by
      rw [map_one, one_mul, ← heq]; exact Subgroup.mem_sup_right hb
    exact (d.mem_of_fixMap_mul_mem_sup hx hT'₂ hS₂ hS₂sc (hS₁ hb) hmem).2
  · intro b hb
    have hmem : μ 1 * b ∈ T'₁.map μ ⊔ S₁ := by
      rw [map_one, one_mul, heq]; exact Subgroup.mem_sup_right hb
    exact (d.mem_of_fixMap_mul_mem_sup hx hT'₁ hS₁ hS₁sc (hS₂ hb) hmem).2

end SupUniq

section GammaNearOne

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- **Every `Γ`-torus `T` has regular points `t ∈ T_♮` arbitrarily close to `1`**: pick a regular
element `Z ∈ 𝔱⁰` (`exists_regular_movedCent`, `exists_mem_lieTorus_adV_eq`), scale `c • Z` small
with `c ≠ 0`, and apply `exists_nhds_isGammaElt_expA_iff`. -/
theorem exists_isGammaElt_torusOf_eq_mem_nhds_one (T : d.GammaTorus)
    {O : Set ↥(GSpin d.QW)} (hO : O ∈ 𝓝 (1 : ↥(GSpin d.QW))) :
    ∃ y : ↥(GSpin d.QW), y ∈ O ∧ d.IsGammaElt y ∧ d.torusOf y = T.val := by
  obtain ⟨_, y₀, hy₀, rfl⟩ := T
  obtain ⟨Z₀, hZ₀g, hZ₀x, hkerZ₀, hreg⟩ := d.exists_regular_movedCent hy₀
  obtain ⟨Z, hZT, hZad⟩ := d.exists_mem_lieTorus_adV_eq hy₀ (S := adV d.QW Z₀) (bform_adV hZ₀g)
    ((commute_iff_adV d.nondeg y₀ hZ₀g).mp hZ₀x)
    (fun w hw => LinearMap.mem_ker.mp (hkerZ₀ ▸ hw))
  have hZL : d.IsGammaEltLie (d.torusOf y₀) Z := by
    refine ⟨hZT, by rw [hZad, hkerZ₀, d.commonFixed_torusOf], fun Y hY hYZ hYf => ?_⟩
    have hYad : Commute (adV d.QW Y) (adV d.QW Z) := by
      apply LinearMap.ext; intro v
      apply CliffordAlgebra.ι_injective d.QW
      rw [mul_apply_eq_comp, mul_apply_eq_comp,
        ι_adV hY.1, ι_adV hZT.1.1, ι_adV hZT.1.1, ι_adV hY.1]
      have hcomm : Y * Z = Z * Y := hYZ
      calc Y * (Z * ι d.QW v - ι d.QW v * Z) - (Z * ι d.QW v - ι d.QW v * Z) * Y
          = (Y * Z) * ι d.QW v - Y * ι d.QW v * Z - Z * ι d.QW v * Y + ι d.QW v * (Z * Y) := by
              noncomm_ring
        _ = (Z * Y) * ι d.QW v - Z * ι d.QW v * Y - Y * ι d.QW v * Z + ι d.QW v * (Y * Z) := by
              rw [hcomm]; noncomm_ring
        _ = Z * (Y * ι d.QW v - ι d.QW v * Y) - (Y * ι d.QW v - ι d.QW v * Y) * Z := by
              noncomm_ring
    rw [hZad] at hYad
    have hYP := hreg _ hYad
    have hYy₀ : Commute Y ((y₀ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
      Commute.symm ((commute_iff_adV d.nondeg y₀ hY.1).mpr hYP.symm.eq)
    refine ⟨hY, fun s hs => ?_, hYf⟩
    refine commute_of_mem_torusOf_of_movedPart d hy₀.2.1 hs hY.1 hYy₀.eq.symm fun v hv => ?_
    exact ((adV_eq_zero_iff_commute d hY.1 v).mp
      (hYf v (by rw [d.commonFixed_torusOf]; exact hv))).eq
  have hZsc : ∀ {c : F}, c ≠ 0 → d.IsGammaEltLie (d.torusOf y₀) (c • Z) := fun {c} hc => by
    refine ⟨(d.lieTorus (d.torusOf y₀)).smul_mem c hZL.1, ?_, fun Y hY hYc hYf => ?_⟩
    · rw [map_smul, LinearMap.ker_smul _ _ hc]
      exact hZL.2.1
    · refine hZL.2.2 Y hY ?_ hYf
      rw [mul_smul_comm, smul_mul_assoc] at hYc
      exact smul_right_injective (CliffordAlgebra d.QW) hc hYc
  obtain ⟨U₁, hU₁, hexp_iff⟩ := d.exists_nhds_isGammaElt_expA_iff
  have hU₂ := d.eventually_exists_mem_torusOf_eq_expA y₀
  obtain ⟨O', hO'sub, hO'open, h1O'⟩ := mem_nhds_iff.mp hO
  have hU₃ : ∀ᶠ X in 𝓝 (0 : CliffordAlgebra d.QW), ∀ t : ↥(GSpin d.QW),
      ((t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F X → t ∈ O' := by
    filter_upwards [eventually_mem_of_isOpen_mul_expA (F := F) hO'open h1O'] with X hX t ht
    exact hX t (by rw [ht, OneMemClass.coe_one, Units.val_one, one_mul])
  have hsmul_tendsto : Tendsto (fun c : F => c • Z) (𝓝 (0 : F)) (𝓝 (0 : CliffordAlgebra d.QW)) := by
    have hc : Continuous (fun c : F => c • Z) :=
      IsModuleTopology.continuous_of_linearMap
        ((LinearMap.id (R := F)).smulRight Z)
    simpa using hc.tendsto 0
  have hev : ∀ᶠ c : F in 𝓝 (0 : F),
      c • Z ∈ U₁ ∧
      (c • Z ∈ d.lieTorus (d.torusOf y₀) → ∃ t : ↥(d.torusOf y₀),
        (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
          expA F (c • Z)) ∧
      (∀ t : ↥(GSpin d.QW),
        ((t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F (c • Z) → t ∈ O') :=
    (hsmul_tendsto.eventually hU₁).and
      ((hsmul_tendsto.eventually hU₂).and (hsmul_tendsto.eventually hU₃))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨c, hc0, hcε⟩ := NormedField.exists_norm_lt F hε
  have hc_prop := hball (by simpa [dist_zero_right] using hcε)
  have hc_ne : c ≠ 0 := norm_pos_iff.mp hc0
  have hL := hZsc hc_ne
  obtain ⟨t, ht⟩ := hc_prop.2.1 hL.1
  have hΓ := (hexp_iff ⟨d.torusOf y₀, y₀, hy₀, rfl⟩ (c • Z) hL.1
    ⟨1, c • Z, hc_prop.1, by simp⟩ t.val ht).mpr hL
  exact ⟨t.val, hO'sub (hc_prop.2.2 t.val ht), hΓ.1, hΓ.2⟩

/-- **Every pair `(T', S)` with `T' ∈ Γ'(G'_x, H'_x)` and `S ≤ T_x` meeting `U ∩ Γ(G,H)` produces
a `Γ`-torus `μ(T') ⊔ S` of `d`**. -/
theorem exists_isGammaElt_fixMap_mul_sup {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    {ω' : Set ↥(d.restrictFix x hx).G} (hω'o : IsOpen ω')
    (h1ω' : (1 : ↥(d.restrictFix x hx).G) ∈ ω')
    {U : Set ↥(GSpin d.QW)}
    (hUfix : ∀ u ∈ U, u ∈ d.torusOf x → fixedSub u = fixedSub x)
    (hcent : ∀ (y' : ↥(GSpin (d.restrictFix x hx).QW)) (u : ↥(GSpin d.QW)),
      u ∈ U → u ∈ d.torusOf x → (d.restrictFix x hx).diag y' ∈ ω' →
      ∀ g : ↥d.G,
        g * d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) =
          d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) * g →
        g * d.diag x = d.diag x * g)
    (T' : (d.restrictFix x hx).GammaTorus) {S : Subgroup ↥(GSpin d.QW)}
    (hS : S ≤ d.torusOf x) {u : ↥(GSpin d.QW)} (huU : u ∈ U) (huΓ : d.IsGammaElt u)
    (huS : d.torusOf u = S) :
    ∃ y : ↥(GSpin d.QW), d.IsGammaElt y ∧
      d.torusOf y =
        T'.val.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S := by
  let d' := d.restrictFix x hx
  let μ := GSpin.map (d.fixIsoW x) d'.nondeg
  have hO : (d'.diag) ⁻¹' ω' ∈ 𝓝 (1 : ↥(GSpin d'.QW)) :=
    (GSpinGGP.continuous_diag d').continuousAt.preimage_mem_nhds
      (by rw [map_one]; exact hω'o.mem_nhds h1ω')
  obtain ⟨y', hy'ω, hy'Γ, hy'T⟩ := d'.exists_isGammaElt_torusOf_eq_mem_nhds_one T' hO
  have huT : u ∈ d.torusOf x := hS (huS ▸ d.self_mem_torusOf u)
  have hfu : fixedSub u = fixedSub x := hUfix u huU huT
  have hcentW : ∀ g : ↥(GSpin d.QW), g * (μ y' * u) = (μ y' * u) * g → g * x = x * g := by
    intro g hg
    have hG := hcent y' u huU huT hy'ω (d.diag g) (by rw [← map_mul, ← map_mul, hg])
    have := congrArg d.fst hG
    simpa [map_mul, fst_diag] using this
  refine ⟨μ y' * u,
    (d.isGammaElt_fixMap_mul_iff hx hxss y' huT hfu huΓ hcentW).mpr hy'Γ, ?_⟩
  rw [d.torusOf_fixMap_mul_gen hx hxss y' huT hfu huΓ.1 huΓ.2.1 hcentW, hy'T, huS]

end GammaNearOne

/-! ## 2. `T_x`-classes of `Γ`-tori, `W_{T_x}(S)`, and finiteness -/

section TxClasses

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- **Finitely many conjugates of `x` in `T_{u₀}`** for any `u₀ ∈ Γ(G,H)` and arbitrary
`x ∈ GSpin(W)(F)` (generalizing `finite_conj_torusOf` by decoupling the torus generator `u₀`
from the element `x` being conjugated). -/
theorem finite_conj_in_torusOf {u₀ : ↥(GSpin d.QW)} (hu₀ : d.IsGammaElt u₀)
    (x : ↥(GSpin d.QW)) :
    {t : ↥(GSpin d.QW) | t ∈ d.torusOf u₀ ∧ ∃ g : ↥(GSpin (d.QW.baseChange (AlgebraicClosure F))),
      g * bcGSpin d.QW x * g⁻¹ = bcGSpin d.QW t}.Finite := by
  classical
  set Kb := AlgebraicClosure F
  set S := {t : ↥(GSpin d.QW) | t ∈ d.torusOf u₀ ∧
    ∃ g : ↥(GSpin (d.QW.baseChange Kb)), g * bcGSpin d.QW x * g⁻¹ = bcGSpin d.QW t}
  obtain ⟨n, e, f, hF, heq⟩ := exists_hypFrame_torusFbar u₀ hu₀
  set U₀ : Module.End Kb (Kb ⊗[F] (Fin d.m → F)) :=
    (specP _ (bcGSpin d.QW u₀) : Kb ⊗[F] (Fin d.m → F) →ₗ[Kb] Kb ⊗[F] (Fin d.m → F))
  set X : Module.End Kb (Kb ⊗[F] (Fin d.m → F)) :=
    (specP _ (bcGSpin d.QW x) : Kb ⊗[F] (Fin d.m → F) →ₗ[Kb] Kb ⊗[F] (Fin d.m → F))
  set R : Set Kbˣ := {c | (minpoly Kb X).IsRoot (c : Kb)}
  have hR : R.Finite :=
    (Polynomial.finite_setOfPred_isRoot
      (minpoly.ne_zero (Algebra.IsIntegral.isIntegral X))).preimage
      Units.val_injective.injOn
  have : Finite R := hR.to_subtype
  have hscal : ∀ t ∈ S, ∃ τ : Fin n → R,
      (∀ w ∈ Module.End.eigenspace U₀ 1, specP _ (bcGSpin d.QW t) w = w) ∧
      ∀ i, specP _ (bcGSpin d.QW t) (e i) = ((τ i : Kbˣ) : Kb) • e i ∧
        specP _ (bcGSpin d.QW t) (f i) = ((((τ i : Kbˣ))⁻¹ : Kbˣ) : Kb) • f i := by
    rintro t ⟨ht, g, hg⟩
    obtain ⟨hW, τ, hτ⟩ : specP _ (bcGSpin d.QW t) ∈ hypTorus (Module.End.eigenspace U₀ 1) e f :=
      heq ▸ Subgroup.mem_map_of_mem _ (bcGSpin_mem_torusFbar ht)
    have hmem : ∀ i, τ i ∈ R := fun i => by
      have he : e i ≠ 0 := fun h0 => by
        have := hF.polar_ef_self i; rw [h0, polar_zero_left] at this; exact zero_ne_one this
      set v := specP _ g⁻¹ (e i)
      have hv : v ≠ 0 := fun h0 => he (by
        have := congrArg (specP _ g) h0
        rw [map_zero, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one] at this
        exact this)
      have hXv : X v = ((τ i : Kbˣ) : Kb) • v := by
        have h1 : specP _ g⁻¹ * specP _ (bcGSpin d.QW t) =
            specP _ (bcGSpin d.QW x) * specP _ g⁻¹ := by
          rw [← map_mul, ← map_mul, ← hg]; congr 1; group
        have h2 := congrArg (fun φ => φ (e i)) h1
        simp only [mul_apply_eq_comp, (hτ i).1, map_smul] at h2
        exact h2.symm
      exact Module.End.hasEigenvalue_iff_isRoot.mp
        (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hXv, hv⟩)
    exact ⟨fun i => ⟨τ i, hmem i⟩, hW, hτ⟩
  set N := Module.finrank Kb (CliffordAlgebra (d.QW.baseChange Kb))
  have hN : 0 < N := Module.finrank_pos
  have hroots : {c : Kbˣ | (c : Kb) ^ N = 1}.Finite :=
    ((Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero hN 1)).preimage
      Units.val_injective.injOn).subset fun c (hc : (c : Kb) ^ N = 1) => by
        simp [Polynomial.IsRoot.def, hc]
  let fib : (Fin n → R) → Set ↥(GSpin (d.QW.baseChange Kb)) := fun τ =>
    {u | ∃ t ∈ S, u = bcGSpin d.QW t ∧
      ∀ i, specP _ u (e i) = ((τ i : Kbˣ) : Kb) • e i ∧
        specP _ u (f i) = ((((τ i : Kbˣ))⁻¹ : Kbˣ) : Kb) • f i}
  have hfib : ∀ τ, (fib τ).Finite := by
    intro τ
    rcases (fib τ).eq_empty_or_nonempty with h0 | ⟨u₀', t₀, ht₀, rfl, hτ₀⟩
    · rw [h0]; exact Set.finite_empty
    refine (hroots.image fun c => bcGSpin d.QW t₀ * scalarGSpin _ c).subset ?_
    rintro _ ⟨t, ht, rfl, hτ⟩
    obtain ⟨-, hW₀, -⟩ := hscal t₀ ht₀
    obtain ⟨-, hW, -⟩ := hscal t ht
    have hP : specP _ (bcGSpin d.QW t) = specP _ (bcGSpin d.QW t₀) :=
      LinearEquiv.toLinearMap_injective (hF.eq_of_scale (t := fun i => (τ i : Kbˣ))
        (fun w hw => hW w hw) hτ (fun w hw => hW₀ w hw) hτ₀)
    obtain ⟨c, hc, htc⟩ := exists_pow_eq_one_of_conj_of_specP_eq (x := x) ht.2 ht₀.2 hP
    exact ⟨c, hc, htc⟩
  refine Set.Finite.of_finite_image ?_ (bcGSpin_injective d.QW).injOn
  refine (Set.finite_iUnion hfib).subset ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨τ, -, hτ⟩ := hscal t ht
  exact Set.mem_iUnion.mpr ⟨τ, t, ht, rfl, hτ⟩

/-- The `Γ`-tori `S ≤ T_x` that meet `U` in their regular set `S_♮`. -/
def TxGammaTorus (x : ↥(GSpin d.QW)) (U : Set ↥(GSpin d.QW)) : Type _ :=
  {S : Subgroup ↥(GSpin d.QW) // S ≤ d.torusOf x ∧ ∃ u ∈ U, d.IsGammaElt u ∧ d.torusOf u = S}

/-- Every `S : TxGammaTorus d x U` contains the central scalars. -/
theorem scalar_mem_txGammaTorus {x : ↥(GSpin d.QW)} {U : Set ↥(GSpin d.QW)}
    (S : d.TxGammaTorus x U) (c : Fˣ) : scalarGSpin d.QW c ∈ S.val := by
  obtain ⟨-, u, -, -, huS⟩ := S.property
  rw [← huS]; exact d.scalar_mem_torusOf u c

/-- Every `S : TxGammaTorus d x U` has compact `S(F)/A(F)`. -/
theorem compactSpace_txGammaTorus {x : ↥(GSpin d.QW)} {U : Set ↥(GSpin d.QW)}
    (S : d.TxGammaTorus x U) : CompactSpace (d.TorusQuot S.val) := by
  obtain ⟨-, u, -, huΓ, huS⟩ := S.property
  rw [← huS]; exact huΓ.2.2

/-- Every `S : TxGammaTorus d x U` contains `x` (when `W'_u = W'_x` on `U ∩ T_x`). -/
theorem mem_txGammaTorus_self {x : ↥(GSpin d.QW)} {U : Set ↥(GSpin d.QW)}
    (hUfix : ∀ u ∈ U, u ∈ d.torusOf x → fixedSub u = fixedSub x)
    (S : d.TxGammaTorus x U) : x ∈ S.val := by
  obtain ⟨hS, u, huU, -, huS⟩ := S.property
  have huT : u ∈ d.torusOf x := hS (huS ▸ d.self_mem_torusOf u)
  rw [← huS]
  refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr
    (Subgroup.mem_centralizer_singleton_iff.mp huT.1).symm, fun v hv => ?_⟩
  rw [hUfix u huU huT] at hv
  exact (_root_.GSpinGGP.mem_fixedSub_iff x v).mp hv

/-- `T_x`-conjugacy on `TxGammaTorus d x U`. -/
def TxTorusConj (x : ↥(GSpin d.QW)) (U : Set ↥(GSpin d.QW)) (S₁ S₂ : d.TxGammaTorus x U) : Prop :=
  ∃ t : ↥(d.torusOf x), S₂.val = S₁.val.map (MulAut.conj (t : ↥(GSpin d.QW))).toMonoidHom

theorem txTorusConj_equivalence (x : ↥(GSpin d.QW)) (U : Set ↥(GSpin d.QW)) :
    Equivalence (d.TxTorusConj x U) where
  refl S := ⟨1, by ext z; simp⟩
  symm := by
    rintro S₁ S₂ ⟨t, ht⟩
    refine ⟨t⁻¹, ?_⟩
    rw [ht, Subgroup.map_map]
    have e : (MulAut.conj ((t⁻¹ : ↥(d.torusOf x)) : ↥(GSpin d.QW))).toMonoidHom.comp
        (MulAut.conj (t : ↥(GSpin d.QW))).toMonoidHom = MonoidHom.id _ := by
      apply MonoidHom.ext; intro a
      change (t : ↥(GSpin d.QW))⁻¹ * ((t : ↥(GSpin d.QW)) * a * (t : ↥(GSpin d.QW))⁻¹) *
        (t : ↥(GSpin d.QW))⁻¹⁻¹ = a
      group
    rw [e, Subgroup.map_id]
  trans := by
    rintro S₁ S₂ S₃ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    refine ⟨t₂ * t₁, ?_⟩
    rw [ht₂, ht₁, Subgroup.map_map]
    congr 1
    apply MonoidHom.ext; intro a
    change (t₂ : ↥(GSpin d.QW)) * ((t₁ : ↥(GSpin d.QW)) * a * (t₁ : ↥(GSpin d.QW))⁻¹) *
      (t₂ : ↥(GSpin d.QW))⁻¹ =
      ((t₂ : ↥(GSpin d.QW)) * (t₁ : ↥(GSpin d.QW))) * a *
      ((t₂ : ↥(GSpin d.QW)) * (t₁ : ↥(GSpin d.QW)))⁻¹
    group

/-- The `T_x`-conjugacy classes of `Γ`-tori `S ≤ T_x` meeting `U ∩ S_♮`. -/
def TxGammaClass (x : ↥(GSpin d.QW)) (U : Set ↥(GSpin d.QW)) : Type _ :=
  Quot (d.TxTorusConj x U)

/-- `N_{T_x}(S)` as a subgroup of `GSpin(W)`. -/
def txNorm (x : ↥(GSpin d.QW)) (S : Subgroup ↥(GSpin d.QW)) : Subgroup ↥(GSpin d.QW) :=
  d.torusOf x ⊓ Subgroup.normalizer (S : Set ↥(GSpin d.QW))

/-- `Z_{T_x}(S)` as a subgroup of `GSpin(W)`. -/
def txCent (x : ↥(GSpin d.QW)) (S : Subgroup ↥(GSpin d.QW)) : Subgroup ↥(GSpin d.QW) :=
  d.torusOf x ⊓ Subgroup.centralizer (S : Set ↥(GSpin d.QW))

/-- `Z_{T_x}(S)` is normal in `N_{T_x}(S)`. -/
instance txCent_subgroupOf_txNorm_normal (x : ↥(GSpin d.QW)) (S : Subgroup ↥(GSpin d.QW)) :
    ((d.txCent x S).subgroupOf (d.txNorm x S)).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  refine ⟨(d.torusOf x).mul_mem ((d.torusOf x).mul_mem g.property.1 hn.1)
    ((d.torusOf x).inv_mem g.property.1), Subgroup.mem_centralizer_iff.mpr fun s hs => ?_⟩
  have hg : (g : ↥(GSpin d.QW))⁻¹ * s * (g : ↥(GSpin d.QW)) ∈ S := by
    have h1 := (g.property.2 ((g : ↥(GSpin d.QW))⁻¹ * s * (g : ↥(GSpin d.QW)))).mpr
    have heq : (g : ↥(GSpin d.QW)) * ((g : ↥(GSpin d.QW))⁻¹ * s * (g : ↥(GSpin d.QW))) *
        (g : ↥(GSpin d.QW))⁻¹ = s := by group
    rw [heq] at h1
    exact h1 hs
  have hnc := Subgroup.mem_centralizer_iff.mp hn.2 _ hg
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  calc s * ((g : ↥(GSpin d.QW)) * (n : ↥(GSpin d.QW)) * (g : ↥(GSpin d.QW))⁻¹)
      = (g : ↥(GSpin d.QW)) * (((g : ↥(GSpin d.QW))⁻¹ * s * (g : ↥(GSpin d.QW))) *
          (n : ↥(GSpin d.QW))) * (g : ↥(GSpin d.QW))⁻¹ := by group
    _ = (g : ↥(GSpin d.QW)) * ((n : ↥(GSpin d.QW)) *
          ((g : ↥(GSpin d.QW))⁻¹ * s * (g : ↥(GSpin d.QW)))) * (g : ↥(GSpin d.QW))⁻¹ := by
        rw [hnc]
    _ = (g : ↥(GSpin d.QW)) * (n : ↥(GSpin d.QW)) * (g : ↥(GSpin d.QW))⁻¹ * s := by group

/-- The relative Weyl group `W_{T_x}(S) = N_{T_x}(S) / Z_{T_x}(S)`. -/
abbrev txWeylQuot (x : ↥(GSpin d.QW)) (S : Subgroup ↥(GSpin d.QW)) : Type _ :=
  ↥(d.txNorm x S) ⧸ (d.txCent x S).subgroupOf (d.txNorm x S)

/-- `|W_{T_x}(S)|`. -/
def txWeylCardOf (x : ↥(GSpin d.QW)) (S : Subgroup ↥(GSpin d.QW)) : ℕ :=
  Nat.card (d.txWeylQuot x S)

/-- `|W_{T_x}(S)|` for a class in `TxGammaClass d x U`. -/
def txWeylCard (x : ↥(GSpin d.QW)) (U : Set ↥(GSpin d.QW)) (cl : d.TxGammaClass x U) : ℕ :=
  d.txWeylCardOf x (Quot.out cl).val

/-- The Weyl group `W(T) = N_{GSpin(W)}(T) / Z_{GSpin(W)}(T)`. -/
abbrev WeylQuot (T : Subgroup ↥(GSpin d.QW)) : Type _ :=
  ↥(Subgroup.normalizer (T : Set ↥(GSpin d.QW))) ⧸
    (Subgroup.centralizer (T : Set ↥(GSpin d.QW))).subgroupOf
      (Subgroup.normalizer (T : Set ↥(GSpin d.QW)))

/-- `W_{T_x}(S)` injects into `W(S)`. -/
theorem txWeylQuot_injective (x : ↥(GSpin d.QW)) (S : Subgroup ↥(GSpin d.QW)) :
    ∃ f : d.txWeylQuot x S →* d.WeylQuot S, Function.Injective f := by
  let ι : ↥(d.txNorm x S) →* ↥(Subgroup.normalizer (S : Set ↥(GSpin d.QW))) :=
    Subgroup.inclusion inf_le_right
  refine ⟨QuotientGroup.map _ _ ι (fun n hn => by
    rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
    exact (Subgroup.mem_subgroupOf.mp hn).2), ?_⟩
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  induction q using QuotientGroup.induction_on with | H n => ?_
  rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  rw [MonoidHom.mem_ker, QuotientGroup.map_mk, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf] at hq
  exact ⟨n.property.1, hq⟩

theorem finite_txWeylQuot (x : ↥(GSpin d.QW)) {u : ↥(GSpin d.QW)} (hu : d.IsGammaElt u) :
    Finite (d.txWeylQuot x (d.torusOf u)) := by
  have := finite_weylQuot hu
  obtain ⟨f, hf⟩ := d.txWeylQuot_injective x (d.torusOf u)
  exact Finite.of_injective f hf

theorem finite_txWeylQuot_of_txGammaTorus {x : ↥(GSpin d.QW)} {U : Set ↥(GSpin d.QW)}
    (S : d.TxGammaTorus x U) : Finite (d.txWeylQuot x S.val) := by
  obtain ⟨-, u, -, huΓ, huS⟩ := S.property
  rw [← huS]; exact d.finite_txWeylQuot x huΓ

theorem txWeylCardOf_pos_of_txGammaTorus {x : ↥(GSpin d.QW)} {U : Set ↥(GSpin d.QW)}
    (S : d.TxGammaTorus x U) : 0 < d.txWeylCardOf x S.val := by
  have := d.finite_txWeylQuot_of_txGammaTorus S
  exact Nat.card_pos

theorem txWeylCard_pos {x : ↥(GSpin d.QW)} {U : Set ↥(GSpin d.QW)} (cl : d.TxGammaClass x U) :
    0 < d.txWeylCard x U cl :=
  d.txWeylCardOf_pos_of_txGammaTorus (Quot.out cl)

/-- Conjugation by `k ∈ N^±(x)` preserves `|W_{T_x}(S)|` (since `k` normalizes `T_x`). -/
theorem txWeylCardOf_map_conj_pmNormalizer {x k : ↥(GSpin d.QW)} (hk : k ∈ d.pmNormalizer x)
    (S : Subgroup ↥(GSpin d.QW)) :
    d.txWeylCardOf x (S.map (MulAut.conj k).toMonoidHom) = d.txWeylCardOf x S := by
  have hN : (d.txNorm x S).map (MulAut.conj k).toMonoidHom =
      d.txNorm x (S.map (MulAut.conj k).toMonoidHom) := by
    ext g
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, txNorm,
      Subgroup.mem_inf, Subgroup.mem_normalizer_iff]
    constructor
    · rintro ⟨a, ⟨haT, haN⟩, rfl⟩
      refine ⟨d.conj_mem_torusOf_of_mem_pmNormalizer hk haT, fun s => ?_⟩
      have heq : ∀ b, k * a * k⁻¹ * (k * b * k⁻¹) * (k * a * k⁻¹)⁻¹ = k * (a * b * a⁻¹) * k⁻¹ :=
        fun b => by group
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨a * b * a⁻¹, (haN b).mp hb, (heq b).symm⟩
      · rintro ⟨b, hb, hbe⟩
        have hb' : k⁻¹ * s * k ∈ S := by
          have h1 : k * (a * (k⁻¹ * s * k) * a⁻¹) * k⁻¹ = k * b * k⁻¹ := by
            calc k * (a * (k⁻¹ * s * k) * a⁻¹) * k⁻¹
                = k * a * k⁻¹ * s * (k * a * k⁻¹)⁻¹ := by group
              _ = k * b * k⁻¹ := hbe.symm
          have h2 : a * (k⁻¹ * s * k) * a⁻¹ = b := mul_left_cancel (mul_right_cancel h1)
          exact (haN (k⁻¹ * s * k)).mpr (h2.symm ▸ hb)
        exact ⟨k⁻¹ * s * k, hb', by group⟩
    · rintro ⟨hgT, hgN⟩
      refine ⟨k⁻¹ * g * k,
        ⟨by simpa using d.conj_mem_torusOf_of_mem_pmNormalizer (inv_mem hk) hgT, fun b => ?_⟩,
        by group⟩
      have h1 := hgN (k * b * k⁻¹)
      have hL : (∃ a ∈ S, k * a * k⁻¹ = k * b * k⁻¹) ↔ b ∈ S :=
        ⟨fun ⟨a, ha, hae⟩ => (mul_left_cancel (mul_right_cancel hae)) ▸ ha,
          fun hb => ⟨b, hb, rfl⟩⟩
      have hR : (∃ a ∈ S, k * a * k⁻¹ = g * (k * b * k⁻¹) * g⁻¹) ↔
          (k⁻¹ * g * k) * b * (k⁻¹ * g * k)⁻¹ ∈ S :=
        ⟨fun ⟨a, ha, hae⟩ => by
          have h2 : k * ((k⁻¹ * g * k) * b * (k⁻¹ * g * k)⁻¹) * k⁻¹ = k * a * k⁻¹ := by
            rw [hae]; group
          exact (mul_left_cancel (mul_right_cancel h2)).symm ▸ ha,
         fun hb => ⟨(k⁻¹ * g * k) * b * (k⁻¹ * g * k)⁻¹, hb, by group⟩⟩
      exact hL.symm.trans (h1.trans hR)
  have hC : (d.txCent x S).map (MulAut.conj k).toMonoidHom =
      d.txCent x (S.map (MulAut.conj k).toMonoidHom) := by
    ext g
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, txCent,
      Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
    constructor
    · rintro ⟨a, ⟨haT, haC⟩, rfl⟩
      refine ⟨d.conj_mem_torusOf_of_mem_pmNormalizer hk haT, fun s hs => ?_⟩
      obtain ⟨b, hb, rfl⟩ := hs
      have hba := haC b hb
      calc (k * b * k⁻¹) * (k * a * k⁻¹) = k * (b * a) * k⁻¹ := by group
        _ = k * (a * b) * k⁻¹ := by rw [hba]
        _ = (k * a * k⁻¹) * (k * b * k⁻¹) := by group
    · rintro ⟨hgT, hgC⟩
      refine ⟨k⁻¹ * g * k,
        ⟨by simpa using d.conj_mem_torusOf_of_mem_pmNormalizer (inv_mem hk) hgT, fun b hb => ?_⟩,
        by group⟩
      have := hgC (k * b * k⁻¹) ⟨b, hb, rfl⟩
      have h1 := congrArg (fun z => k⁻¹ * z * k) this
      simpa [mul_assoc] using h1
  let eN : ↥(d.txNorm x S) ≃* ↥(d.txNorm x (S.map (MulAut.conj k).toMonoidHom)) :=
    (Subgroup.equivMapOfInjective _ (MulAut.conj k).toMonoidHom (MulAut.conj k).injective).trans
      (MulEquiv.subgroupCongr hN)
  have hmapC : ((d.txCent x S).subgroupOf (d.txNorm x S)).map eN.toMonoidHom =
      (d.txCent x (S.map (MulAut.conj k).toMonoidHom)).subgroupOf
        (d.txNorm x (S.map (MulAut.conj k).toMonoidHom)) := by
    ext y
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [← hC]
      exact ⟨z.val, hz, rfl⟩
    · intro hy
      rw [← hC] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      have hzN : z ∈ d.txNorm x S := ⟨hz.1, Subgroup.centralizer_le_normalizer _ hz.2⟩
      exact ⟨⟨z, hzN⟩, hz, Subtype.ext hzy⟩
  exact (Nat.card_congr (QuotientGroup.congr _ _ eN hmapC).toEquiv).symm

/-- **Finiteness of `TxGammaClass d x U`**: the forgetful map `TxGammaClass d x U → GammaClass d`
has finite target (`finite_gammaClass d`) and finite fibres (each fibre embeds into the finite
conjugacy set `{t ∈ S₀ | ∃ g, g t g⁻¹ = x}`, `finite_conj_in_torusOf`, via
`centralizer_eq_map_sup`). -/
theorem finite_txGammaClass {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    {U : Set ↥(GSpin d.QW)}
    (hUfix : ∀ u ∈ U, u ∈ d.torusOf x → fixedSub u = fixedSub x) :
    Finite (d.TxGammaClass x U) := by
  classical
  have := finite_gammaClass d
  let forget : d.TxGammaClass x U → GammaClass d :=
    Quot.lift (fun S => Quot.mk d.TorusConj ⟨S.val, by
      obtain ⟨-, u, -, huΓ, huS⟩ := S.property; exact ⟨u, huΓ, huS⟩⟩)
      (fun S₁ S₂ ⟨t, ht⟩ => Quot.sound ⟨t.val, ht⟩)
  suffices hfib : ∀ c : GammaClass d, Finite {cl : d.TxGammaClass x U // forget cl = c} by
    have : Finite (Σ c : GammaClass d, {cl : d.TxGammaClass x U // forget cl = c}) :=
      Finite.instSigma
    exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv forget)
  intro c
  rcases isEmpty_or_nonempty {cl : d.TxGammaClass x U // forget cl = c} with hE | ⟨⟨cl₀, hcl₀⟩⟩
  · exact Finite.of_subsingleton
  set S₀ := Quot.out cl₀
  obtain ⟨hS₀, u₀, hu₀U, hu₀Γ, hu₀S⟩ := S₀.property
  have hfin : {t : ↥(GSpin d.QW) | t ∈ S₀.val ∧
      ∃ g : ↥(GSpin (d.QW.baseChange (AlgebraicClosure F))),
        g * bcGSpin d.QW x * g⁻¹ = bcGSpin d.QW t}.Finite := by
    rw [← hu₀S]; exact d.finite_conj_in_torusOf hu₀Γ x
  have : Finite {t : ↥(GSpin d.QW) | t ∈ S₀.val ∧
      ∃ g : ↥(GSpin (d.QW.baseChange (AlgebraicClosure F))),
        g * bcGSpin d.QW x * g⁻¹ = bcGSpin d.QW t} := hfin.to_subtype
  have hex_conj : ∀ cl : {cl : d.TxGammaClass x U // forget cl = c},
      ∃ g : ↥(GSpin d.QW), (Quot.out cl.val).val = S₀.val.map (MulAut.conj g).toMonoidHom := by
    intro cl
    have h1 : forget cl.val = forget cl₀ := cl.property.trans hcl₀.symm
    have h2 : Quot.mk d.TorusConj ⟨(Quot.out cl.val).val, by
        obtain ⟨-, u, -, huΓ, huS⟩ := (Quot.out cl.val).property; exact ⟨u, huΓ, huS⟩⟩ =
        Quot.mk d.TorusConj ⟨S₀.val, u₀, hu₀Γ, hu₀S⟩ := by
      have ea : forget cl.val =
          Quot.mk d.TorusConj ⟨(Quot.out cl.val).val, by
            obtain ⟨-, u, -, huΓ, huS⟩ := (Quot.out cl.val).property; exact ⟨u, huΓ, huS⟩⟩ := by
        conv_lhs => rw [← Quot.out_eq (cl.val : Quot (d.TxTorusConj x U))]
      have eb : forget cl₀ = Quot.mk d.TorusConj ⟨S₀.val, u₀, hu₀Γ, hu₀S⟩ := by
        conv_lhs => rw [← Quot.out_eq (cl₀ : Quot (d.TxTorusConj x U))]
      exact ea.symm.trans (h1.trans eb)
    exact (torusConj_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact h2.symm))
  choose g_of hg_of using hex_conj
  let ψ : {cl : d.TxGammaClass x U // forget cl = c} →
      {t : ↥(GSpin d.QW) | t ∈ S₀.val ∧
        ∃ g : ↥(GSpin (d.QW.baseChange (AlgebraicClosure F))),
          g * bcGSpin d.QW x * g⁻¹ = bcGSpin d.QW t} := fun cl =>
    ⟨(g_of cl)⁻¹ * x * g_of cl, by
      have hxS : x ∈ (Quot.out cl.val).val := d.mem_txGammaTorus_self hUfix (Quot.out cl.val)
      rw [hg_of cl] at hxS
      obtain ⟨t, htS₀, htx⟩ := hxS
      have ht_eq : (g_of cl)⁻¹ * x * g_of cl = t := by
        change g_of cl * t * (g_of cl)⁻¹ = x at htx
        rw [← htx]; group
      exact ⟨ht_eq ▸ htS₀, bcGSpin d.QW (g_of cl)⁻¹, by simp [map_mul, map_inv]⟩⟩
  refine Finite.of_injective ψ fun cl₁ cl₂ heq => ?_
  have hxeq : (g_of cl₁)⁻¹ * x * g_of cl₁ = (g_of cl₂)⁻¹ * x * g_of cl₂ :=
    congrArg Subtype.val heq
  set h := g_of cl₂ * (g_of cl₁)⁻¹
  have hhx : h ∈ Subgroup.centralizer {x} := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    change h * x = x * h
    have h1 := congrArg (fun z => g_of cl₂ * z * (g_of cl₁)⁻¹) hxeq
    simpa [h, mul_assoc] using h1
  rw [centralizer_eq_map_sup d.nondeg (d.fixIsoW x) (d.restrictFix x hx).nondeg hxss
    d.fixIsoW_range] at hhx
  have hhx' : h ∈ (⊤ : Subgroup ↥(GSpin (d.restrictFix x hx).QW)).map
      (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ d.torusOf x := by
    rwa [← MonoidHom.range_eq_map]
  obtain ⟨a, -, t, htT, hat⟩ := d.exists_fixMap_mul_eq_of_mem_sup hx ⊤ le_rfl hhx'
  apply Subtype.ext
  rw [← Quot.out_eq (cl₁.val : Quot (d.TxTorusConj x U)),
    ← Quot.out_eq (cl₂.val : Quot (d.TxTorusConj x U))]
  refine Quot.sound ⟨⟨t, htT⟩, ?_⟩
  have h1 : (Quot.out cl₂.val).val =
      (Quot.out cl₁.val).val.map (MulAut.conj h).toMonoidHom := by
    rw [hg_of cl₂, hg_of cl₁, Subgroup.map_map]
    congr 1
    apply MonoidHom.ext; intro z
    change g_of cl₂ * z * (g_of cl₂)⁻¹ = h * (g_of cl₁ * z * (g_of cl₁)⁻¹) * h⁻¹
    simp only [h]; group
  rw [h1]
  ext z
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun ⟨w, hw, hwz⟩ => ⟨w, hw, ?_⟩, fun ⟨w, hw, hwz⟩ => ⟨w, hw, ?_⟩⟩
  · rw [← hwz, ← hat]
    have htw : t * w * t⁻¹ ∈ d.torusOf x :=
      (d.torusOf x).mul_mem ((d.torusOf x).mul_mem htT ((Quot.out cl₁.val).property.1 hw))
        ((d.torusOf x).inv_mem htT)
    have hcomm := (d.commute_fixMap_of_mem_torusOf hx htw a).eq
    calc t * w * t⁻¹
        = GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * (t * w * t⁻¹) *
            (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a)⁻¹ := by
          rw [← hcomm, mul_inv_cancel_right]
      _ = GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * t * w *
            (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * t)⁻¹ := by group
  · rw [← hwz, ← hat]
    have htw : t * w * t⁻¹ ∈ d.torusOf x :=
      (d.torusOf x).mul_mem ((d.torusOf x).mul_mem htT ((Quot.out cl₁.val).property.1 hw))
        ((d.torusOf x).inv_mem htT)
    have hcomm := (d.commute_fixMap_of_mem_torusOf hx htw a).eq
    calc GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * t * w *
          (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * t)⁻¹
        = GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * (t * w * t⁻¹) *
            (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a)⁻¹ := by group
      _ = t * w * t⁻¹ := by rw [← hcomm, mul_inv_cancel_right]

end TxClasses

/-! ## 3. The class map `descentClassMap`, `pmTwist`, and the `C_x`-action -/

section ClassMapAndPmAction

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

private theorem pmNormalizer_pres_fixIsoW (g : ↥(d.pmNormalizer x))
    (w : Fin (d.fixDim x) → F) :
    ∃ w', specP d.QW (g : ↥(GSpin d.QW)) (d.fixIsoW x w) = d.fixIsoW x w' :=
  let ⟨w', hw'⟩ := d.fixIsoW_surj x
    (mapsTo_fixedSub_of_commute (d.commute_specP_of_mem_pmNormalizer g.property) _
      (d.fixIsoW_mem x w))
  ⟨w', hw'.symm⟩

/-- **The twist automorphism `τ_k : GSpin(W'_x) ≃* GSpin(W'_x)`** induced by conjugation by
`k ∈ N^±(x)`, satisfying `μ(τ_k a) = k μ(a) k⁻¹`. -/
def pmTwist (k : ↥(d.pmNormalizer x)) :
    ↥(GSpin (d.restrictFix x hx).QW) ≃* ↥(GSpin (d.restrictFix x hx).QW) := by
  let τ := (GSpin.exists_conj_map_monoidHom d.nondeg (d.fixIsoW x)
    (d.restrictFix x hx).nondeg (d.pmNormalizer_pres_fixIsoW k)).choose
  let hτ := (GSpin.exists_conj_map_monoidHom d.nondeg (d.fixIsoW x)
    (d.restrictFix x hx).nondeg (d.pmNormalizer_pres_fixIsoW k)).choose_spec.2
  let τi := (GSpin.exists_conj_map_monoidHom d.nondeg (d.fixIsoW x)
    (d.restrictFix x hx).nondeg (d.pmNormalizer_pres_fixIsoW k⁻¹)).choose
  let hτi := (GSpin.exists_conj_map_monoidHom d.nondeg (d.fixIsoW x)
    (d.restrictFix x hx).nondeg (d.pmNormalizer_pres_fixIsoW k⁻¹)).choose_spec.2
  have hinj := GSpin.map_injective (d.fixIsoW x) (d.restrictFix x hx).nondeg
  exact
    { toFun := τ
      invFun := τi
      left_inv := fun a => hinj (by rw [hτi, hτ]; simp; group)
      right_inv := fun a => hinj (by rw [hτ, hτi]; simp; group)
      map_mul' := τ.map_mul }

theorem map_pmTwist (k : ↥(d.pmNormalizer x)) (a : ↥(GSpin (d.restrictFix x hx).QW)) :
    GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg (d.pmTwist hx k a) =
      (k : ↥(GSpin d.QW)) * GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a *
        (k : ↥(GSpin d.QW))⁻¹ :=
  (GSpin.exists_conj_map_monoidHom d.nondeg (d.fixIsoW x) (d.restrictFix x hx).nondeg
    (d.pmNormalizer_pres_fixIsoW k)).choose_spec.2 a

theorem pmTwist_one (a : ↥(GSpin (d.restrictFix x hx).QW)) :
    d.pmTwist hx 1 a = a :=
  GSpin.map_injective _ _ (by rw [d.map_pmTwist]; simp)

theorem pmTwist_mul (k₁ k₂ : ↥(d.pmNormalizer x)) (a : ↥(GSpin (d.restrictFix x hx).QW)) :
    d.pmTwist hx (k₁ * k₂) a = d.pmTwist hx k₁ (d.pmTwist hx k₂ a) :=
  GSpin.map_injective _ _ (by
    rw [d.map_pmTwist, d.map_pmTwist, d.map_pmTwist]; simp [Subgroup.coe_mul]; group)

theorem isGammaElt_pmTwist_iff (k : ↥(d.pmNormalizer x))
    (y' : ↥(GSpin (d.restrictFix x hx).QW)) :
    (d.restrictFix x hx).IsGammaElt (d.pmTwist hx k y') ↔ (d.restrictFix x hx).IsGammaElt y' := by
  rw [← isGammaElt_map_iff (d := d) (d' := d.restrictFix x hx) (d.fixIsoW x), d.map_pmTwist,
    ← isGammaElt_map_iff (d := d) (d' := d.restrictFix x hx) (d.fixIsoW x)]
  refine ⟨fun h => ?_, fun h => d.isGammaElt_conj h k.val⟩
  have h' := d.isGammaElt_conj h k.val⁻¹
  simpa [mul_assoc] using h'

theorem torusOf_pmTwist (k : ↥(d.pmNormalizer x)) (y' : ↥(GSpin (d.restrictFix x hx).QW)) :
    (d.restrictFix x hx).torusOf (d.pmTwist hx k y') =
      ((d.restrictFix x hx).torusOf y').map (d.pmTwist hx k).toMonoidHom := by
  apply Subgroup.map_injective (GSpin.map_injective (d.fixIsoW x) (d.restrictFix x hx).nondeg)
  rw [← torusOf_map (d := d) (d' := d.restrictFix x hx) (d.fixIsoW x), d.map_pmTwist,
    d.torusOf_conj, torusOf_map (d := d) (d' := d.restrictFix x hx) (d.fixIsoW x),
    Subgroup.map_map, Subgroup.map_map]
  congr 1
  apply MonoidHom.ext; intro a
  exact (d.map_pmTwist hx k a).symm

/-- For `k ∈ Z(x)`, `pmTwist k` is inner conjugation by some `a' ∈ GSpin(W'_x)`. -/
theorem exists_pmTwist_eq_conj_of_mem_centralizer
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    {k : ↥(d.pmNormalizer x)} (hk : (k : ↥(GSpin d.QW)) ∈ Subgroup.centralizer {x}) :
    ∃ a' : ↥(GSpin (d.restrictFix x hx).QW),
      ∀ y', d.pmTwist hx k y' = a' * y' * a'⁻¹ := by
  rw [centralizer_eq_map_sup d.nondeg (d.fixIsoW x) (d.restrictFix x hx).nondeg hxss
    d.fixIsoW_range] at hk
  have hk' : (k : ↥(GSpin d.QW)) ∈
      (⊤ : Subgroup ↥(GSpin (d.restrictFix x hx).QW)).map
        (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ d.torusOf x := by
    rwa [← MonoidHom.range_eq_map]
  obtain ⟨a', -, t, htT, hat⟩ := d.exists_fixMap_mul_eq_of_mem_sup hx ⊤ le_rfl hk'
  refine ⟨a', fun y' => GSpin.map_injective (d.fixIsoW x) (d.restrictFix x hx).nondeg ?_⟩
  rw [d.map_pmTwist, ← hat, map_mul, map_mul, map_inv]
  have hcomm := (d.commute_fixMap_of_mem_torusOf hx htT y').eq
  calc GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a' * t *
        GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' *
        (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a' * t)⁻¹
      = GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a' *
          (t * GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * t⁻¹) *
          (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a')⁻¹ := by group
    _ = GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a' *
          GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' *
          (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a')⁻¹ := by
        rw [hcomm, mul_inv_cancel_right]

/-- Conjugating a `d'`-torus by `k ∈ N^±(x)` commutes with `μ` and preserves `|W'(T')|`. -/
theorem weylCardOf_map_pmTwist (k : ↥(d.pmNormalizer x))
    (T' : Subgroup ↥(GSpin (d.restrictFix x hx).QW)) :
    weylCardOf (d.restrictFix x hx) (T'.map (d.pmTwist hx k).toMonoidHom) =
      weylCardOf (d.restrictFix x hx) T' :=
  Subgroup.relIndex_centralizer_normalizer_map_equiv T' (d.pmTwist hx k)

/-- **The descent class map `Φ : GammaClass d' × TxGammaClass d x U → GammaClass d`**,
sending `([T'], [S])` to `[μ(T') ⊔ S]`. -/
def descentClassMap
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    {ω' : Set ↥(d.restrictFix x hx).G} (hω'o : IsOpen ω')
    (h1ω' : (1 : ↥(d.restrictFix x hx).G) ∈ ω')
    {U : Set ↥(GSpin d.QW)}
    (hUfix : ∀ u ∈ U, u ∈ d.torusOf x → fixedSub u = fixedSub x)
    (hcent : ∀ (y' : ↥(GSpin (d.restrictFix x hx).QW)) (u : ↥(GSpin d.QW)),
      u ∈ U → u ∈ d.torusOf x → (d.restrictFix x hx).diag y' ∈ ω' →
      ∀ g : ↥d.G,
        g * d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) =
          d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) * g →
        g * d.diag x = d.diag x * g) :
    GammaClass (d.restrictFix x hx) × d.TxGammaClass x U → GammaClass d :=
  fun p => Quot.liftOn₂ p.1 p.2
    (fun T' S => Quot.mk d.TorusConj ⟨T'.val.map
      (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S.val, by
        obtain ⟨hS, u, huU, huΓ, huS⟩ := S.property
        exact d.exists_isGammaElt_fixMap_mul_sup hx hxss hω'o h1ω' hUfix hcent T' hS huU huΓ huS⟩)
    (fun T' S₁ S₂ ⟨t, ht⟩ => Quot.sound ⟨t.val, by
      change T'.val.map _ ⊔ S₂.val = (T'.val.map _ ⊔ S₁.val).map (MulAut.conj t.val).toMonoidHom
      rw [Subgroup.map_sup, ht]
      congr 1
      ext z
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩
        refine ⟨GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a, ⟨a, ha, rfl⟩, ?_⟩
        rw [(d.commute_fixMap_of_mem_torusOf hx t.property a).eq, mul_inv_cancel_right]
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        refine ⟨a, ha, ?_⟩
        rw [(d.commute_fixMap_of_mem_torusOf hx t.property a).eq, mul_inv_cancel_right]⟩)
    (fun T'₁ T'₂ S ⟨a', ha'⟩ => Quot.sound
      ⟨GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a', by
        set μ := GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg
        change T'₂.val.map μ ⊔ S.val = (T'₁.val.map μ ⊔ S.val).map (MulAut.conj (μ a')).toMonoidHom
        rw [Subgroup.map_sup, ha', Subgroup.map_map, Subgroup.map_map]
        congr 1
        · congr 1
          apply MonoidHom.ext; intro b
          change μ (a' * b * a'⁻¹) = μ a' * μ b * (μ a')⁻¹
          rw [map_mul, map_mul, map_inv]
        · ext z
          simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
          refine ⟨fun hz => ⟨z, hz, ?_⟩, ?_⟩
          · rw [← (d.commute_fixMap_of_mem_torusOf hx (S.property.1 hz) a').eq,
              mul_inv_cancel_right]
          · rintro ⟨w, hw, rfl⟩
            rwa [← (d.commute_fixMap_of_mem_torusOf hx (S.property.1 hw) a').eq,
              mul_inv_cancel_right]⟩)

/-- The representative torus of `descentClassMap (c', cl)` is `GSpin(W)`-conjugate to
`μ(T'_{c'}) ⊔ S_{cl}`. -/
theorem exists_conj_out_descentClassMap
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    {ω' : Set ↥(d.restrictFix x hx).G} (hω'o : IsOpen ω')
    (h1ω' : (1 : ↥(d.restrictFix x hx).G) ∈ ω')
    {U : Set ↥(GSpin d.QW)}
    (hUfix : ∀ u ∈ U, u ∈ d.torusOf x → fixedSub u = fixedSub x)
    (hcent : ∀ (y' : ↥(GSpin (d.restrictFix x hx).QW)) (u : ↥(GSpin d.QW)),
      u ∈ U → u ∈ d.torusOf x → (d.restrictFix x hx).diag y' ∈ ω' →
      ∀ g : ↥d.G,
        g * d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) =
          d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) * g →
        g * d.diag x = d.diag x * g)
    (p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U) :
    ∃ g : ↥(GSpin d.QW),
      (Quot.out p.1).val.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔
          (Quot.out p.2).val =
        (Quot.out (d.descentClassMap hx hxss hω'o h1ω' hUfix hcent p)).val.map
          (MulAut.conj g).toMonoidHom := by
  let c := d.descentClassMap hx hxss hω'o h1ω' hUfix hcent p
  let T0 : d.GammaTorus := ⟨(Quot.out p.1).val.map
      (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ (Quot.out p.2).val, by
        obtain ⟨hS, u, huU, huΓ, huS⟩ := (Quot.out p.2).property
        exact d.exists_isGammaElt_fixMap_mul_sup hx hxss hω'o h1ω' hUfix hcent
          (Quot.out p.1) hS huU huΓ huS⟩
  have h1 : c = Quot.mk d.TorusConj T0 := by
    change d.descentClassMap hx hxss hω'o h1ω' hUfix hcent (p.1, p.2) = _
    conv_lhs => rw [← Quot.out_eq (p.1 : Quot (d.restrictFix x hx).TorusConj),
      ← Quot.out_eq (p.2 : Quot (d.TxTorusConj x U))]
    rfl
  have h2 : Quot.mk d.TorusConj (Quot.out c) = Quot.mk d.TorusConj T0 :=
    (Quot.out_eq (c : Quot d.TorusConj)).trans h1
  exact torusConj_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact h2)

/-- Action of `k ∈ N^±(x)` on `GammaClass d'`. -/
def pmActW (k : ↥(d.pmNormalizer x)) :
    GammaClass (d.restrictFix x hx) → GammaClass (d.restrictFix x hx) :=
  Quot.lift
    (fun T' => Quot.mk (d.restrictFix x hx).TorusConj
      ⟨T'.val.map (d.pmTwist hx k).toMonoidHom, by
        obtain ⟨y', hy'Γ, hy'T⟩ := T'.property
        exact ⟨d.pmTwist hx k y', (d.isGammaElt_pmTwist_iff hx k y').mpr hy'Γ, by
          rw [d.torusOf_pmTwist, hy'T]⟩⟩)
    (fun T'₁ T'₂ ⟨a', ha'⟩ => Quot.sound ⟨d.pmTwist hx k a', by
      change T'₂.val.map (d.pmTwist hx k).toMonoidHom =
        (T'₁.val.map (d.pmTwist hx k).toMonoidHom).map
          (MulAut.conj (d.pmTwist hx k a')).toMonoidHom
      rw [ha', Subgroup.map_map, Subgroup.map_map]
      congr 1
      apply MonoidHom.ext; intro b
      change d.pmTwist hx k (a' * b * a'⁻¹) =
        d.pmTwist hx k a' * d.pmTwist hx k b * (d.pmTwist hx k a')⁻¹
      rw [map_mul, map_mul, map_inv]⟩)

/-- Action of `k ∈ N^±(x)` on `TxGammaClass d x U` (when `N^±(x)` stabilizes `U`). -/
def pmActTx {U : Set ↥(GSpin d.QW)}
    (hUpm : ∀ g : ↥(GSpin d.QW), g ∈ d.pmNormalizer x → ∀ u ∈ U, g * u * g⁻¹ ∈ U)
    (k : ↥(d.pmNormalizer x)) :
    d.TxGammaClass x U → d.TxGammaClass x U :=
  Quot.lift
    (fun S => Quot.mk (d.TxTorusConj x U)
      ⟨S.val.map (MulAut.conj (k : ↥(GSpin d.QW))).toMonoidHom, by
        obtain ⟨hS, u, huU, huΓ, huS⟩ := S.property
        refine ⟨?_, k.val * u * k.val⁻¹, hUpm k.val k.property u huU,
          d.isGammaElt_conj huΓ k.val, by rw [d.torusOf_conj, huS]⟩
        rintro _ ⟨z, hz, rfl⟩
        exact d.conj_mem_torusOf_of_mem_pmNormalizer k.property (hS hz)⟩)
    (fun S₁ S₂ ⟨t, ht⟩ => Quot.sound
      ⟨⟨k.val * t.val * k.val⁻¹,
          d.conj_mem_torusOf_of_mem_pmNormalizer k.property t.property⟩, by
        change S₂.val.map (MulAut.conj k.val).toMonoidHom =
          (S₁.val.map (MulAut.conj k.val).toMonoidHom).map
            (MulAut.conj (k.val * t.val * k.val⁻¹)).toMonoidHom
        rw [ht, Subgroup.map_map, Subgroup.map_map]
        congr 1
        apply MonoidHom.ext; intro z
        change k.val * (t.val * z * t.val⁻¹) * k.val⁻¹ =
          (k.val * t.val * k.val⁻¹) * (k.val * z * k.val⁻¹) * (k.val * t.val * k.val⁻¹)⁻¹
        group⟩)

theorem pmActW_eq_of_mem_centralizer
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    {k : ↥(d.pmNormalizer x)} (hk : (k : ↥(GSpin d.QW)) ∈ Subgroup.centralizer {x})
    (c' : GammaClass (d.restrictFix x hx)) : d.pmActW hx k c' = c' := by
  obtain ⟨a', ha'⟩ := d.exists_pmTwist_eq_conj_of_mem_centralizer hx hxss hk
  induction c' using Quot.ind with | mk T' => ?_
  refine (Quot.sound ⟨a', ?_⟩).symm
  change T'.val.map (d.pmTwist hx k).toMonoidHom = T'.val.map (MulAut.conj a').toMonoidHom
  congr 1
  apply MonoidHom.ext; exact ha'

include hx in
theorem pmActTx_eq_of_mem_centralizer
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    {U : Set ↥(GSpin d.QW)}
    (hUpm : ∀ g : ↥(GSpin d.QW), g ∈ d.pmNormalizer x → ∀ u ∈ U, g * u * g⁻¹ ∈ U)
    {k : ↥(d.pmNormalizer x)} (hk : (k : ↥(GSpin d.QW)) ∈ Subgroup.centralizer {x})
    (cl : d.TxGammaClass x U) : d.pmActTx hUpm k cl = cl := by
  rw [centralizer_eq_map_sup d.nondeg (d.fixIsoW x) (d.restrictFix x hx).nondeg hxss
    d.fixIsoW_range] at hk
  have hk' : (k : ↥(GSpin d.QW)) ∈
      (⊤ : Subgroup ↥(GSpin (d.restrictFix x hx).QW)).map
        (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ d.torusOf x := by
    rwa [← MonoidHom.range_eq_map]
  obtain ⟨a', -, t, htT, hat⟩ := d.exists_fixMap_mul_eq_of_mem_sup hx ⊤ le_rfl hk'
  induction cl using Quot.ind with | mk S => ?_
  refine (Quot.sound ⟨⟨t, htT⟩, ?_⟩).symm
  change S.val.map (MulAut.conj k.val).toMonoidHom = S.val.map (MulAut.conj t).toMonoidHom
  ext z
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  have hact : ∀ w ∈ S.val, k.val * w * k.val⁻¹ = t * w * t⁻¹ := fun w hw => by
    rw [← hat]
    have htw : t * w * t⁻¹ ∈ d.torusOf x :=
      (d.torusOf x).mul_mem ((d.torusOf x).mul_mem htT (S.property.1 hw))
        ((d.torusOf x).inv_mem htT)
    have hcomm := (d.commute_fixMap_of_mem_torusOf hx htw a').eq
    calc GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a' * t * w *
          (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a' * t)⁻¹
        = GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a' * (t * w * t⁻¹) *
            (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a')⁻¹ := by group
      _ = t * w * t⁻¹ := by rw [← hcomm, mul_inv_cancel_right]
  exact ⟨fun ⟨w, hw, hwz⟩ => ⟨w, hw, (hact w hw).symm.trans hwz⟩,
    fun ⟨w, hw, hwz⟩ => ⟨w, hw, (hact w hw).trans hwz⟩⟩

theorem pmActW_mul (k₁ k₂ : ↥(d.pmNormalizer x)) (c' : GammaClass (d.restrictFix x hx)) :
    d.pmActW hx (k₁ * k₂) c' = d.pmActW hx k₁ (d.pmActW hx k₂ c') := by
  induction c' using Quot.ind with | mk T' => ?_
  change Quot.mk _ _ = Quot.mk _ _
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  change T'.val.map (d.pmTwist hx (k₁ * k₂)).toMonoidHom =
    (T'.val.map (d.pmTwist hx k₂).toMonoidHom).map (d.pmTwist hx k₁).toMonoidHom
  rw [Subgroup.map_map]
  congr 1
  apply MonoidHom.ext; exact d.pmTwist_mul hx k₁ k₂

theorem pmActTx_mul {U : Set ↥(GSpin d.QW)}
    (hUpm : ∀ g : ↥(GSpin d.QW), g ∈ d.pmNormalizer x → ∀ u ∈ U, g * u * g⁻¹ ∈ U)
    (k₁ k₂ : ↥(d.pmNormalizer x)) (cl : d.TxGammaClass x U) :
    d.pmActTx hUpm (k₁ * k₂) cl = d.pmActTx hUpm k₁ (d.pmActTx hUpm k₂ cl) := by
  induction cl using Quot.ind with | mk S => ?_
  change Quot.mk _ _ = Quot.mk _ _
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  change S.val.map (MulAut.conj (k₁ * k₂ : ↥(d.pmNormalizer x)).val).toMonoidHom =
    (S.val.map (MulAut.conj k₂.val).toMonoidHom).map (MulAut.conj k₁.val).toMonoidHom
  rw [Subgroup.map_map]
  congr 1
  apply MonoidHom.ext; intro z
  change (k₁.val * k₂.val) * z * (k₁.val * k₂.val)⁻¹ = k₁.val * (k₂.val * z * k₂.val⁻¹) * k₁.val⁻¹
  group

/-- **The action of `C_x = N^±(x)/Z(x)` on `GammaClass d' × TxGammaClass d x U`**. -/
def pmAct (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    {U : Set ↥(GSpin d.QW)}
    (hUpm : ∀ g : ↥(GSpin d.QW), g ∈ d.pmNormalizer x → ∀ u ∈ U, g * u * g⁻¹ ∈ U)
    (r : d.pmQuot x) (p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U) :
    GammaClass (d.restrictFix x hx) × d.TxGammaClass x U :=
  Quotient.liftOn' r (fun k => (d.pmActW hx k p.1, d.pmActTx hUpm k p.2)) (fun k₁ k₂ h => by
    have hk : (k₁⁻¹ * k₂ : ↥(d.pmNormalizer x)).val ∈ Subgroup.centralizer {x} :=
      Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h)
    have heq : k₂ = k₁ * (k₁⁻¹ * k₂) := by group
    rw [heq, d.pmActW_mul, d.pmActTx_mul,
      d.pmActW_eq_of_mem_centralizer hx hxss hk,
      d.pmActTx_eq_of_mem_centralizer hx hxss hUpm hk])

theorem pmAct_mk (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    {U : Set ↥(GSpin d.QW)}
    (hUpm : ∀ g : ↥(GSpin d.QW), g ∈ d.pmNormalizer x → ∀ u ∈ U, g * u * g⁻¹ ∈ U)
    (k : ↥(d.pmNormalizer x)) (p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U) :
    d.pmAct hx hxss hUpm (QuotientGroup.mk k) p = (d.pmActW hx k p.1, d.pmActTx hUpm k p.2) :=
  rfl

/-- `pmAct` preserves `descentClassMap`. -/
theorem descentClassMap_pmAct
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    {ω' : Set ↥(d.restrictFix x hx).G} (hω'o : IsOpen ω')
    (h1ω' : (1 : ↥(d.restrictFix x hx).G) ∈ ω')
    {U : Set ↥(GSpin d.QW)}
    (hUfix : ∀ u ∈ U, u ∈ d.torusOf x → fixedSub u = fixedSub x)
    (hUpm : ∀ g : ↥(GSpin d.QW), g ∈ d.pmNormalizer x → ∀ u ∈ U, g * u * g⁻¹ ∈ U)
    (hcent : ∀ (y' : ↥(GSpin (d.restrictFix x hx).QW)) (u : ↥(GSpin d.QW)),
      u ∈ U → u ∈ d.torusOf x → (d.restrictFix x hx).diag y' ∈ ω' →
      ∀ g : ↥d.G,
        g * d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) =
          d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) * g →
        g * d.diag x = d.diag x * g)
    (r : d.pmQuot x) (p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U) :
    d.descentClassMap hx hxss hω'o h1ω' hUfix hcent (d.pmAct hx hxss hUpm r p) =
      d.descentClassMap hx hxss hω'o h1ω' hUfix hcent p := by
  induction r using QuotientGroup.induction_on with | H k => ?_
  obtain ⟨c', cl⟩ := p
  induction c' using Quot.ind with | mk T' => ?_
  induction cl using Quot.ind with | mk S => ?_
  refine (Quot.sound ⟨k.val, ?_⟩).symm
  set μ := GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg
  change (T'.val.map (d.pmTwist hx k).toMonoidHom).map μ ⊔
      S.val.map (MulAut.conj k.val).toMonoidHom =
    (T'.val.map μ ⊔ S.val).map (MulAut.conj k.val).toMonoidHom
  rw [Subgroup.map_sup, Subgroup.map_map, Subgroup.map_map]
  congr 1
  congr 1
  apply MonoidHom.ext; intro a
  exact d.map_pmTwist hx k a

/-- `pmAct` preserves `|W'(c')|`. -/
theorem weylCard_pmAct_fst (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    {U : Set ↥(GSpin d.QW)}
    (hUpm : ∀ g : ↥(GSpin d.QW), g ∈ d.pmNormalizer x → ∀ u ∈ U, g * u * g⁻¹ ∈ U)
    (r : d.pmQuot x) (p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U) :
    weylCard (d.restrictFix x hx) (d.pmAct hx hxss hUpm r p).1 =
      weylCard (d.restrictFix x hx) p.1 := by
  induction r using QuotientGroup.induction_on with | H k => ?_
  rw [d.pmAct_mk]
  have h1 : Quot.mk (d.restrictFix x hx).TorusConj (Quot.out (d.pmActW hx k p.1)) =
      Quot.mk (d.restrictFix x hx).TorusConj
        ⟨(Quot.out p.1).val.map (d.pmTwist hx k).toMonoidHom, by
          obtain ⟨y', hy'Γ, hy'T⟩ := (Quot.out p.1).property
          exact ⟨d.pmTwist hx k y', (d.isGammaElt_pmTwist_iff hx k y').mpr hy'Γ, by
            rw [d.torusOf_pmTwist, hy'T]⟩⟩ := by
    rw [Quot.out_eq (d.pmActW hx k p.1 : Quot (d.restrictFix x hx).TorusConj)]
    conv_lhs => rw [← Quot.out_eq (p.1 : Quot (d.restrictFix x hx).TorusConj)]
    rfl
  obtain ⟨a', ha'⟩ := torusConj_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact h1.symm)
  change weylCardOf (d.restrictFix x hx) (Quot.out (d.pmActW hx k p.1)).val =
    weylCardOf (d.restrictFix x hx) (Quot.out p.1).val
  rw [ha', weylCardOf_map_conj, d.weylCardOf_map_pmTwist hx k]

/-- `pmAct` preserves `|W_{T_x}(cl)|`. -/
theorem txWeylCard_pmAct_snd
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    {U : Set ↥(GSpin d.QW)}
    (hUpm : ∀ g : ↥(GSpin d.QW), g ∈ d.pmNormalizer x → ∀ u ∈ U, g * u * g⁻¹ ∈ U)
    (r : d.pmQuot x) (p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U) :
    d.txWeylCard x U (d.pmAct hx hxss hUpm r p).2 = d.txWeylCard x U p.2 := by
  induction r using QuotientGroup.induction_on with | H k => ?_
  rw [d.pmAct_mk]
  have h1 : Quot.mk (d.TxTorusConj x U) (Quot.out (d.pmActTx hUpm k p.2)) =
      Quot.mk (d.TxTorusConj x U)
        ⟨(Quot.out p.2).val.map (MulAut.conj k.val).toMonoidHom, by
          obtain ⟨hS, u, huU, huΓ, huS⟩ := (Quot.out p.2).property
          refine ⟨?_, k.val * u * k.val⁻¹, hUpm k.val k.property u huU,
            d.isGammaElt_conj huΓ k.val, by rw [d.torusOf_conj, huS]⟩
          rintro _ ⟨z, hz, rfl⟩
          exact d.conj_mem_torusOf_of_mem_pmNormalizer k.property (hS hz)⟩ := by
    rw [Quot.out_eq (d.pmActTx hUpm k p.2 : Quot (d.TxTorusConj x U))]
    conv_lhs => rw [← Quot.out_eq (p.2 : Quot (d.TxTorusConj x U))]
    rfl
  obtain ⟨t, ht⟩ := (d.txTorusConj_equivalence x U).eqvGen_iff.mp (Quot.eqvGen_exact h1.symm)
  change d.txWeylCardOf x (Quot.out (d.pmActTx hUpm k p.2)).val =
    d.txWeylCardOf x (Quot.out p.2).val
  rw [ht, d.txWeylCardOf_map_conj_pmNormalizer (d.centralizer_le_pmNormalizer x t.property.1),
    d.txWeylCardOf_map_conj_pmNormalizer k.property]

end ClassMapAndPmAction

/-! ## 4. Covering pieces on `T/A` and the exact weight bijection -/

section ExactWeightBijection

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- The pullback piece `P(g, w) ⊆ T/A`: cosets `q` whose `(g * n)`-conjugate lands in
`descentDomain hx ω' U`, for `g ∈ GSpin(W)` and `w = [n] ∈ W(T)`. -/
def descentPiece (ω' : Set ↥(d.restrictFix x hx).G) (U : Set ↥(GSpin d.QW))
    (T : Subgroup ↥(GSpin d.QW)) (g : ↥(GSpin d.QW)) (w : d.WeylQuot T) :
    Set (d.TorusQuot T) :=
  {q | (g * (Quotient.out w : ↥(Subgroup.normalizer (T : Set ↥(GSpin d.QW)))).val) *
      ((Quotient.out q : ↥T) : ↥(GSpin d.QW)) *
      (g * (Quotient.out w : ↥(Subgroup.normalizer (T : Set ↥(GSpin d.QW)))).val)⁻¹ ∈
    d.descentDomain hx ω' U}

/-- Membership in `descentPiece` is independent of the choice of representative `n` of `w ∈ W(T)`
and of representative `t ∈ T` of `q ∈ T/A`. -/
theorem mem_descentPiece_iff {ω' : Set ↥(d.restrictFix x hx).G} {U : Set ↥(GSpin d.QW)}
    (hUsc : ∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U)
    {T : Subgroup ↥(GSpin d.QW)} (g : ↥(GSpin d.QW))
    (n : ↥(Subgroup.normalizer (T : Set ↥(GSpin d.QW)))) (t : ↥T) :
    (t : d.TorusQuot T) ∈ d.descentPiece hx ω' U T g (QuotientGroup.mk n) ↔
      (g * n.val) * t.val * (g * n.val)⁻¹ ∈ d.descentDomain hx ω' U := by
  change (g * (Quotient.out (QuotientGroup.mk n : d.WeylQuot T)).val) *
      ((Quotient.out (t : d.TorusQuot T) : ↥T) : ↥(GSpin d.QW)) *
      (g * (Quotient.out (QuotientGroup.mk n : d.WeylQuot T)).val)⁻¹ ∈
      d.descentDomain hx ω' U ↔ _
  -- Replace `Quotient.out (mk t)` by `t * sc c`
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (d.scalarsIn T) t
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp s.property
  have ht : ((Quotient.out (t : d.TorusQuot T) : ↥T) : ↥(GSpin d.QW)) =
      t.val * scalarGSpin d.QW c := by
    rw [hs, Subgroup.coe_mul, ← hc]
  -- Replace `Quotient.out (mk n)` by `n * z` with `z ∈ Z(T)`
  obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul
    ((Subgroup.centralizer (T : Set ↥(GSpin d.QW))).subgroupOf
      (Subgroup.normalizer (T : Set ↥(GSpin d.QW)))) n
  have hzC : z.val.val ∈ Subgroup.centralizer (T : Set ↥(GSpin d.QW)) :=
    Subgroup.mem_subgroupOf.mp z.property
  have hzt : z.val.val * t.val * z.val.val⁻¹ = t.val := by
    have := Subgroup.mem_centralizer_iff.mp hzC t.val t.property
    rw [← this, mul_inv_cancel_right]
  have hconj : (g * (Quotient.out (QuotientGroup.mk n : d.WeylQuot T)).val) *
      (t.val * scalarGSpin d.QW c) *
      (g * (Quotient.out (QuotientGroup.mk n : d.WeylQuot T)).val)⁻¹ =
      ((g * n.val) * t.val * (g * n.val)⁻¹) * scalarGSpin d.QW c := by
    rw [hz, Subgroup.coe_mul]
    set h := g * (n.val * z.val.val)
    have hsc : h * (t.val * scalarGSpin d.QW c) * h⁻¹ =
        (h * t.val * h⁻¹) * scalarGSpin d.QW c := by
      calc h * (t.val * scalarGSpin d.QW c) * h⁻¹
          = h * t.val * (scalarGSpin d.QW c * h⁻¹) := by group
        _ = h * t.val * (h⁻¹ * scalarGSpin d.QW c) := by rw [(scalarGSpin_commute d.QW c h⁻¹).eq]
        _ = (h * t.val * h⁻¹) * scalarGSpin d.QW c := by group
    rw [hsc]
    congr 1
    calc g * (n.val * z.val.val) * t.val * (g * (n.val * z.val.val))⁻¹
        = (g * n.val) * (z.val.val * t.val * z.val.val⁻¹) * (g * n.val)⁻¹ := by group
      _ = (g * n.val) * t.val * (g * n.val)⁻¹ := by rw [hzt]
  rw [ht, hconj, d.mul_scalar_mem_descentDomain_iff hx hUsc]

/-- `descentPiece` is open in `T/A` when `g T g⁻¹ = μ(T') ⊔ S`. -/
theorem isOpen_descentPiece {ω' : Set ↥(d.restrictFix x hx).G} (hω'o : IsOpen ω')
    (hω'sc : ∀ (c : Fˣ) (g : ↥(d.restrictFix x hx).G),
      g ∈ ω' → g * (d.restrictFix x hx).diag (scalarGSpin (d.restrictFix x hx).QW c) ∈ ω')
    {U : Set ↥(GSpin d.QW)} (hUoT : IsOpen (Subtype.val ⁻¹' U : Set ↥(d.torusOf x)))
    (hUsc : ∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U)
    {T : Subgroup ↥(GSpin d.QW)} {T' : Subgroup ↥(GSpin (d.restrictFix x hx).QW)}
    {S : Subgroup ↥(GSpin d.QW)} (hS : S ≤ d.torusOf x)
    [CompactSpace ((d.restrictFix x hx).TorusQuot T')] [CompactSpace (d.TorusQuot S)]
    {g : ↥(GSpin d.QW)}
    (hg : T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S =
      T.map (MulAut.conj g).toMonoidHom)
    (w : d.WeylQuot T) :
    IsOpen (d.descentPiece hx ω' U T g w) := by
  let n := (Quotient.out w : ↥(Subgroup.normalizer (T : Set ↥(GSpin d.QW)))).val
  have hnT : T.map (MulAut.conj n).toMonoidHom = T := by
    ext y
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    have hnorm := (Quotient.out w).property
    refine ⟨fun ⟨t, ht, hty⟩ => hty ▸ (hnorm t).mp ht, fun hy => ?_⟩
    refine ⟨n⁻¹ * y * n, ?_, by group⟩
    have := (hnorm (n⁻¹ * y * n)).mpr
    have heq : n * (n⁻¹ * y * n) * n⁻¹ = y := by group
    rw [heq] at this
    exact this hy
  have hgn : T.map (MulAut.conj (g * n)).toMonoidHom =
      T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S := by
    calc T.map (MulAut.conj (g * n)).toMonoidHom
        = (T.map (MulAut.conj n).toMonoidHom).map (MulAut.conj g).toMonoidHom := by
          rw [Subgroup.map_map]
          congr 1
          apply MonoidHom.ext; intro a
          change (g * n) * a * (g * n)⁻¹ = g * (n * a * n⁻¹) * g⁻¹; group
      _ = T.map (MulAut.conj g).toMonoidHom := by rw [hnT]
      _ = _ := hg.symm
  have hKopen : IsOpen {q : d.TorusQuot (T.map (MulAut.conj (g * n)).toMonoidHom) |
      ((Quotient.out q : ↥(T.map (MulAut.conj (g * n)).toMonoidHom)) : ↥(GSpin d.QW)) ∈
        d.descentDomain hx ω' U} := by
    have h0 := d.isOpen_preimage_descentDomain_sup hx hω'o hUoT T' hS hω'sc hUsc
    exact hgn ▸ h0
  let E := d.torusQuotConj T (g * n)
  have hpre : d.descentPiece hx ω' U T g w =
      E ⁻¹' {q : d.TorusQuot (T.map (MulAut.conj (g * n)).toMonoidHom) |
        ((Quotient.out q : ↥(T.map (MulAut.conj (g * n)).toMonoidHom)) : ↥(GSpin d.QW)) ∈
          d.descentDomain hx ω' U} := by
    ext q
    induction q using QuotientGroup.induction_on with | H t => ?_
    simp only [Set.mem_preimage]
    change (t : d.TorusQuot T) ∈ d.descentPiece hx ω' U T g w ↔
      ((Quotient.out (E (t : d.TorusQuot T)) :
        ↥(T.map (MulAut.conj (g * n)).toMonoidHom)) : ↥(GSpin d.QW)) ∈ d.descentDomain hx ω' U
    have hq_eq : E (t : d.TorusQuot T) =
        ((d.torusConjHomeomorph T (g * n) t : ↥(T.map (MulAut.conj (g * n)).toMonoidHom)) :
          d.TorusQuot (T.map (MulAut.conj (g * n)).toMonoidHom)) := rfl
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul
      (d.scalarsIn (T.map (MulAut.conj (g * n)).toMonoidHom))
      (d.torusConjHomeomorph T (g * n) t)
    obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp s.property
    have hout : ((Quotient.out (E (t : d.TorusQuot T)) :
        ↥(T.map (MulAut.conj (g * n)).toMonoidHom)) : ↥(GSpin d.QW)) =
        (g * n) * t.val * (g * n)⁻¹ * scalarGSpin d.QW c := by
      rw [hq_eq, hs, Subgroup.coe_mul, d.coe_torusConjHomeomorph, ← hc]
    rw [hout, d.mul_scalar_mem_descentDomain_iff hx hUsc]
    have hw : w = QuotientGroup.mk (Quotient.out w) := (QuotientGroup.out_eq' w).symm
    conv_lhs => rw [hw]
    exact d.mem_descentPiece_iff hx hUsc g (Quotient.out w) t
  rw [hpre]
  exact hKopen.preimage E.continuous

/-- Bundled algebraic, covering, rigidity, and centralizer hypotheses on a descent domain
`(ω', U, Ω)` around `x` (supplied directly by `exists_descentDomain`). -/
structure DescentDomainProps (ω' : Set ↥(d.restrictFix x hx).G)
    (U : Set ↥(GSpin d.QW)) (Ω : Set ↥d.G) : Prop where
  hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW)
  hUsc : ∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U
  hUpm : ∀ g : ↥(GSpin d.QW), g ∈ d.pmNormalizer x → ∀ u ∈ U, g * u * g⁻¹ ∈ U
  hUfix : ∀ u ∈ U, u ∈ d.torusOf x → fixedSub u = fixedSub x
  htw : ∀ g : ↥(GSpin d.QW), g ∈ d.pmNormalizer x →
    ∀ y'₁ y'₂ : ↥(GSpin (d.restrictFix x hx).QW),
      g * GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₁ * g⁻¹ =
        GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₂ →
      (d.restrictFix x hx).diag y'₁ ∈ ω' → (d.restrictFix x hx).diag y'₂ ∈ ω'
  hrig : ∀ (y'₁ y'₂ : ↥(GSpin (d.restrictFix x hx).QW)) (u₁ u₂ : ↥(GSpin d.QW)),
    u₁ ∈ U → u₁ ∈ d.torusOf x → (d.restrictFix x hx).diag y'₁ ∈ ω' →
    u₂ ∈ U → u₂ ∈ d.torusOf x → (d.restrictFix x hx).diag y'₂ ∈ ω' →
    ∀ (g : ↥(GSpin d.QW)) (c : Fˣ),
      g * (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₁ * u₁) * g⁻¹ =
        GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₂ * u₂ * scalarGSpin d.QW c →
      g ∈ d.pmNormalizer x
  hcov : ∀ t : ↥(GSpin d.QW), d.diag t ∈ Ω →
    ∃ (g : ↥(GSpin d.QW)) (c : Fˣ) (y' : ↥(GSpin (d.restrictFix x hx).QW))
      (u : ↥(GSpin d.QW)), u ∈ U ∧ u ∈ d.torusOf x ∧ (d.restrictFix x hx).diag y' ∈ ω' ∧
      g * t * g⁻¹ = GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u *
        scalarGSpin d.QW c
  hcent : ∀ (y' : ↥(GSpin (d.restrictFix x hx).QW)) (u : ↥(GSpin d.QW)),
    u ∈ U → u ∈ d.torusOf x → (d.restrictFix x hx).diag y' ∈ ω' →
    ∀ g : ↥d.G,
      g * d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) =
        d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) * g →
      g * d.diag x = d.diag x * g

/-- **Covering on `T/A`**: if `out q ∈ T_♮` and `diag (out q) ∈ Ω`, then `q ∈ P(g_p, w)` for
some pair `p` in the fibre `Φ⁻¹(c)` and some `w ∈ W(T)`. -/
theorem exists_mem_descentPiece_of_mem_Ω
    {ω' : Set ↥(d.restrictFix x hx).G} {U : Set ↥(GSpin d.QW)} {Ω : Set ↥d.G}
    (hD : d.DescentDomainProps hx ω' U Ω)
    (Φ : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U → GammaClass d)
    (hΦ_mk : ∀ (T' : (d.restrictFix x hx).GammaTorus) (S : d.TxGammaTorus x U)
      (hΓ : ∃ y, d.IsGammaElt y ∧ d.torusOf y =
        T'.val.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S.val),
      Φ (Quot.mk (d.restrictFix x hx).TorusConj T', Quot.mk (d.TxTorusConj x U) S) =
        Quot.mk d.TorusConj ⟨T'.val.map
          (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S.val, hΓ⟩)
    (c : GammaClass d)
    (gOf : ∀ _p : {p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U // Φ p = c},
      ↥(GSpin d.QW))
    (hgOf : ∀ p, (Quot.out p.val.1).val.map
        (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ (Quot.out p.val.2).val =
      (Quot.out c).val.map (MulAut.conj (gOf p)).toMonoidHom)
    (q : d.TorusQuot (Quot.out c).val)
    (hqΓ : d.IsGammaElt ((Quotient.out q : ↥(Quot.out c).val) : ↥(GSpin d.QW)))
    (hqT : d.torusOf ((Quotient.out q : ↥(Quot.out c).val) : ↥(GSpin d.QW)) = (Quot.out c).val)
    (hqΩ : d.diag ((Quotient.out q : ↥(Quot.out c).val) : ↥(GSpin d.QW)) ∈ Ω) :
    ∃ (p : {p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U // Φ p = c})
      (w : d.WeylQuot (Quot.out c).val),
      q ∈ d.descentPiece hx ω' U (Quot.out c).val (gOf p) w := by
  have hxss := hD.hxss
  have hUsc := hD.hUsc
  have hUpm := hD.hUpm
  have hUfix := hD.hUfix
  have htw := hD.htw
  have hcov := hD.hcov
  have hcent := hD.hcent
  let T := (Quot.out c).val
  let d' := d.restrictFix x hx
  let μ := GSpin.map (d.fixIsoW x) d'.nondeg
  let t := (Quotient.out q : ↥T)
  obtain ⟨h, y', u, huT, hyu, hy'ω, huU⟩ :=
    d.exists_conj_mem_descentDomain_of_mem_Ω hx hUsc hcov hqΩ
  have hhtΓ : d.IsGammaElt (μ y' * u) := hyu ▸ d.isGammaElt_conj hqΓ h
  have hfu : fixedSub u = fixedSub x := hUfix u huU huT
  have hcentW : ∀ g : ↥(GSpin d.QW), g * (μ y' * u) = (μ y' * u) * g → g * x = x * g := by
    intro g hg
    have hG := hcent y' u huU huT hy'ω (d.diag g) (by rw [← map_mul, ← map_mul, hg])
    have := congrArg d.fst hG
    simpa [map_mul, fst_diag] using this
  have huΓ : d.IsGammaElt u :=
    d.isGammaElt_of_isGammaElt_fixMap_mul hx hxss y' huT hfu hcentW hhtΓ
  have hy'Γ : d'.IsGammaElt y' :=
    (d.isGammaElt_fixMap_mul_iff hx hxss y' huT hfu huΓ hcentW).mp hhtΓ
  have hTu : d.torusOf u ≤ d.torusOf x := by
    intro z hz
    have hxu : x ∈ d.torusOf u := ⟨Subgroup.mem_centralizer_singleton_iff.mpr
      (Subgroup.mem_centralizer_singleton_iff.mp huT.1).symm, fun v hv => by
        rw [hfu] at hv; exact (_root_.GSpinGGP.mem_fixedSub_iff x v).mp hv⟩
    refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr (huΓ.2.1 z hz x hxu).symm.eq.symm, ?_⟩
    rw [← hfu]; exact hz.2
  have hTeq : T.map (MulAut.conj h).toMonoidHom = (d'.torusOf y').map μ ⊔ d.torusOf u := by
    change (Quot.out c).val.map (MulAut.conj h).toMonoidHom = _
    rw [← hqT, ← d.torusOf_conj, ← hyu]
    exact d.torusOf_fixMap_mul_gen hx hxss y' huT hfu huΓ.1 huΓ.2.1 hcentW
  let T'₀ : d'.GammaTorus := ⟨d'.torusOf y', y', hy'Γ, rfl⟩
  let S₀ : d.TxGammaTorus x U := ⟨d.torusOf u, hTu, u, huU, huΓ, rfl⟩
  let c' : GammaClass d' := Quot.mk d'.TorusConj T'₀
  let cl : d.TxGammaClass x U := Quot.mk (d.TxTorusConj x U) S₀
  have hΓ_sup : ∃ y, d.IsGammaElt y ∧ d.torusOf y = T'₀.val.map μ ⊔ S₀.val :=
    ⟨μ y' * u, hhtΓ, d.torusOf_fixMap_mul_gen hx hxss y' huT hfu huΓ.1 huΓ.2.1 hcentW⟩
  have hΦ : Φ (c', cl) = c := by
    rw [hΦ_mk T'₀ S₀ hΓ_sup, ← Quot.out_eq (c : Quot d.TorusConj)]
    exact (Quot.sound ⟨h, hTeq.symm⟩).symm
  let p : {p : GammaClass d' × d.TxGammaClass x U // Φ p = c} := ⟨(c', cl), hΦ⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ↥(GSpin d'.QW),
      (Quot.out c').val = T'₀.val.map (MulAut.conj a₀).toMonoidHom :=
    torusConj_equivalence.eqvGen_iff.mp
      (Quot.eqvGen_exact (Quot.out_eq (c' : Quot d'.TorusConj)).symm)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ↥(d.torusOf x),
      (Quot.out cl).val = S₀.val.map (MulAut.conj t₀.val).toMonoidHom :=
    (d.txTorusConj_equivalence x U).eqvGen_iff.mp
      (Quot.eqvGen_exact (Quot.out_eq (cl : Quot (d.TxTorusConj x U))).symm)
  let k₀ := μ a₀ * t₀.val
  have hk₀_cent : k₀ ∈ Subgroup.centralizer {x} := by
    rw [centralizer_eq_map_sup d.nondeg (d.fixIsoW x) d'.nondeg hxss d.fixIsoW_range]
    exact Subgroup.mul_mem_sup ⟨a₀, rfl⟩ t₀.property
  have hk₀_pm : k₀ ∈ d.pmNormalizer x := d.centralizer_le_pmNormalizer x hk₀_cent
  have hk₀_map : ((d'.torusOf y').map μ ⊔ d.torusOf u).map (MulAut.conj k₀).toMonoidHom =
      (Quot.out c').val.map μ ⊔ (Quot.out cl).val := by
    rw [Subgroup.map_sup, ha₀, ht₀, Subgroup.map_map, Subgroup.map_map]
    congr 1
    · congr 1
      apply MonoidHom.ext; intro b
      change k₀ * μ b * k₀⁻¹ = μ (a₀ * b * a₀⁻¹)
      have hcomm := (d.commute_fixMap_of_mem_torusOf hx t₀.property b).eq
      rw [map_mul, map_mul, map_inv]
      calc μ a₀ * t₀.val * μ b * (μ a₀ * t₀.val)⁻¹
          = μ a₀ * (t₀.val * μ b * t₀.val⁻¹) * (μ a₀)⁻¹ := by group
        _ = μ a₀ * μ b * (μ a₀)⁻¹ := by rw [hcomm, mul_inv_cancel_right]
    · ext z
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      have hact : ∀ w ∈ d.torusOf u, k₀ * w * k₀⁻¹ = t₀.val * w * t₀.val⁻¹ := fun w hw => by
        have htw : t₀.val * w * t₀.val⁻¹ ∈ d.torusOf x :=
          (d.torusOf x).mul_mem ((d.torusOf x).mul_mem t₀.property (hTu hw))
            ((d.torusOf x).inv_mem t₀.property)
        have hcomm := (d.commute_fixMap_of_mem_torusOf hx htw a₀).eq
        calc μ a₀ * t₀.val * w * (μ a₀ * t₀.val)⁻¹
            = μ a₀ * (t₀.val * w * t₀.val⁻¹) * (μ a₀)⁻¹ := by group
          _ = t₀.val * w * t₀.val⁻¹ := by rw [← hcomm, mul_inv_cancel_right]
      exact ⟨fun ⟨w, hw, hwz⟩ => ⟨w, hw, (hact w hw).symm.trans hwz⟩,
        fun ⟨w, hw, hwz⟩ => ⟨w, hw, (hact w hw).trans hwz⟩⟩
  let n₁ := (gOf p)⁻¹ * k₀ * h
  have hn₁_map : T.map (MulAut.conj n₁).toMonoidHom = T := by
    have h1 : T.map (MulAut.conj (k₀ * h)).toMonoidHom =
        T.map (MulAut.conj (gOf p)).toMonoidHom := by
      rw [← hgOf p, ← hk₀_map, ← hTeq, Subgroup.map_map]
      congr 1
      apply MonoidHom.ext; intro z
      change (k₀ * h) * z * (k₀ * h)⁻¹ = k₀ * (h * z * h⁻¹) * k₀⁻¹
      group
    have h2 := congrArg (Subgroup.map (MulAut.conj (gOf p)⁻¹).toMonoidHom) h1
    simp only [Subgroup.map_map] at h2
    have eL : (MulAut.conj (gOf p)⁻¹).toMonoidHom.comp (MulAut.conj (k₀ * h)).toMonoidHom =
        (MulAut.conj n₁).toMonoidHom := by
      apply MonoidHom.ext; intro z
      change (gOf p)⁻¹ * ((k₀ * h) * z * (k₀ * h)⁻¹) * (gOf p)⁻¹⁻¹ = n₁ * z * n₁⁻¹
      simp only [n₁]; group
    have eR : (MulAut.conj (gOf p)⁻¹).toMonoidHom.comp (MulAut.conj (gOf p)).toMonoidHom =
        MonoidHom.id _ := by
      apply MonoidHom.ext; intro z
      change (gOf p)⁻¹ * (gOf p * z * (gOf p)⁻¹) * (gOf p)⁻¹⁻¹ = z; group
    rwa [eL, eR, Subgroup.map_id] at h2
  have hn₁ : n₁ ∈ Subgroup.normalizer (T : Set ↥(GSpin d.QW)) := fun z => by
    have hmem : n₁ * z * n₁⁻¹ ∈ T.map (MulAut.conj n₁).toMonoidHom ↔ z ∈ T := by
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact ⟨fun ⟨a, ha, hae⟩ => (mul_left_cancel (mul_right_cancel hae)) ▸ ha,
        fun hz => ⟨z, hz, rfl⟩⟩
    rw [hn₁_map] at hmem
    exact hmem.symm
  refine ⟨p, QuotientGroup.mk ⟨n₁, hn₁⟩, ?_⟩
  rw [← QuotientGroup.out_eq' q, d.mem_descentPiece_iff hx hUsc (gOf p) ⟨n₁, hn₁⟩ t]
  have heq : (gOf p * n₁) * t.val * (gOf p * n₁)⁻¹ = k₀ * (h * t.val * h⁻¹) * k₀⁻¹ := by
    simp only [n₁]; group
  rw [heq]
  exact d.conj_mem_descentDomain_of_mem_pmNormalizer hx hUpm htw hk₀_pm
    ⟨y', u, huT, hyu, hy'ω, huU⟩

private lemma map_conj_fixMap_mul_sup {d : GGPData F} {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (T' : Subgroup ↥(GSpin (d.restrictFix x hx).QW)) (S : Subgroup ↥(GSpin d.QW))
    (hS : S ≤ d.torusOf x) (a : ↥(GSpin (d.restrictFix x hx).QW))
    {t : ↥(GSpin d.QW)} (ht : t ∈ d.torusOf x) :
    let μ := GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg
    (T'.map μ ⊔ S).map (MulAut.conj (μ a * t)).toMonoidHom =
      (T'.map (MulAut.conj a).toMonoidHom).map μ ⊔ S.map (MulAut.conj t).toMonoidHom := by
  intro μ
  rw [Subgroup.map_sup, Subgroup.map_map, Subgroup.map_map]
  congr 1
  · congr 1
    apply MonoidHom.ext; intro b
    change (μ a * t) * μ b * (μ a * t)⁻¹ = μ (a * b * a⁻¹)
    rw [map_mul, map_mul, map_inv]
    have hcomm := (d.commute_fixMap_of_mem_torusOf hx ht b).eq
    calc (μ a * t) * μ b * (μ a * t)⁻¹
        = μ a * (t * μ b * t⁻¹) * (μ a)⁻¹ := by group
      _ = μ a * μ b * (μ a)⁻¹ := by rw [hcomm, mul_inv_cancel_right]
  · ext z
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    have hact : ∀ w ∈ S, (μ a * t) * w * (μ a * t)⁻¹ = t * w * t⁻¹ := fun w hw => by
      have htw : t * w * t⁻¹ ∈ d.torusOf x :=
        (d.torusOf x).mul_mem ((d.torusOf x).mul_mem ht (hS hw)) ((d.torusOf x).inv_mem ht)
      have hcomm := (d.commute_fixMap_of_mem_torusOf hx htw a).eq
      calc (μ a * t) * w * (μ a * t)⁻¹
          = μ a * (t * w * t⁻¹) * (μ a)⁻¹ := by group
        _ = t * w * t⁻¹ := by rw [← hcomm, mul_inv_cancel_right]
    exact ⟨fun ⟨w, hw, hwz⟩ => ⟨w, hw, (hact w hw).symm.trans hwz⟩,
      fun ⟨w, hw, hwz⟩ => ⟨w, hw, (hact w hw).trans hwz⟩⟩

private def descentTorus {d : GGPData F} {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)) {U : Set ↥(GSpin d.QW)}
    (p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U) : Subgroup ↥(GSpin d.QW) :=
  (Quot.out p.1).val.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ (Quot.out p.2).val

private lemma pmAct_eq_of_conj_sup_eq {d : GGPData F} {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    {U : Set ↥(GSpin d.QW)}
    (hUpm : ∀ g : ↥(GSpin d.QW), g ∈ d.pmNormalizer x → ∀ u ∈ U, g * u * g⁻¹ ∈ U)
    (p₁ p₂ : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U)
    (k : ↥(d.pmNormalizer x))
    (hkK : (descentTorus hx p₁).map (MulAut.conj k.val).toMonoidHom = descentTorus hx p₂) :
    p₂ = d.pmAct hx hxss hUpm (QuotientGroup.mk k) p₁ := by
  let d' := d.restrictFix x hx
  let μ := GSpin.map (d.fixIsoW x) d'.nondeg
  have hLHS : (descentTorus hx p₁).map (MulAut.conj k.val).toMonoidHom =
      ((Quot.out p₁.1).val.map (d.pmTwist hx k).toMonoidHom).map μ ⊔
        (Quot.out p₁.2).val.map (MulAut.conj k.val).toMonoidHom := by
    simp only [descentTorus, Subgroup.map_sup, Subgroup.map_map]
    congr 1; congr 1
    apply MonoidHom.ext; intro a
    exact (d.map_pmTwist hx k a).symm
  rw [hLHS] at hkK
  have hT'₁sc : ∀ c : Fˣ, scalarGSpin d'.QW c ∈
      (Quot.out p₁.1).val.map (d.pmTwist hx k).toMonoidHom := fun c => by
    obtain ⟨y', -, hy'T⟩ := (Quot.out p₁.1).property
    refine ⟨scalarGSpin d'.QW c, hy'T ▸ d'.scalar_mem_torusOf y' c, ?_⟩
    exact GSpin.map_injective (d.fixIsoW x) d'.nondeg (by
      rw [MulEquiv.coe_toMonoidHom, d.map_pmTwist, map_scalarGSpin,
        (scalarGSpin_commute d.QW c k.val).eq.symm, mul_inv_cancel_right])
  have hT'₂sc : ∀ c : Fˣ, scalarGSpin d'.QW c ∈ (Quot.out p₂.1).val := fun c => by
    obtain ⟨y', -, hy'T⟩ := (Quot.out p₂.1).property
    exact hy'T ▸ d'.scalar_mem_torusOf y' c
  have hS₁le : (Quot.out p₁.2).val.map (MulAut.conj k.val).toMonoidHom ≤ d.torusOf x := by
    rintro _ ⟨z, hz, rfl⟩
    exact d.conj_mem_torusOf_of_mem_pmNormalizer k.property ((Quot.out p₁.2).property.1 hz)
  have hS₁sc : ∀ c : Fˣ, scalarGSpin d.QW c ∈
      (Quot.out p₁.2).val.map (MulAut.conj k.val).toMonoidHom := fun c =>
    ⟨scalarGSpin d.QW c, d.scalar_mem_txGammaTorus (Quot.out p₁.2) c, by
      change k.val * scalarGSpin d.QW c * k.val⁻¹ = scalarGSpin d.QW c
      rw [(scalarGSpin_commute d.QW c k.val).eq.symm, mul_inv_cancel_right]⟩
  obtain ⟨hT'eq, hSeq⟩ := (d.eq_and_eq_of_map_fixMap_sup_eq hx hT'₁sc hT'₂sc hS₁le
    (Quot.out p₂.2).property.1 hS₁sc (d.scalar_mem_txGammaTorus (Quot.out p₂.2))).mp hkK
  rw [d.pmAct_mk]
  refine Prod.ext ?_ ?_
  · rw [← Quot.out_eq (p₂.1 : Quot d'.TorusConj)]
    conv_rhs => rw [← Quot.out_eq (p₁.1 : Quot d'.TorusConj)]
    exact congrArg (Quot.mk _) (Subtype.ext hT'eq.symm)
  · rw [← Quot.out_eq (p₂.2 : Quot (d.TxTorusConj x U))]
    conv_rhs => rw [← Quot.out_eq (p₁.2 : Quot (d.TxTorusConj x U))]
    exact congrArg (Quot.mk _) (Subtype.ext hSeq.symm)

private lemma exists_pmNormalizer_map_sup {d : GGPData F} {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    {U : Set ↥(GSpin d.QW)}
    (hUpm : ∀ g : ↥(GSpin d.QW), g ∈ d.pmNormalizer x → ∀ u ∈ U, g * u * g⁻¹ ∈ U)
    (p₁ : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U)
    (r : d.pmQuot x) :
    ∃ k' : ↥(d.pmNormalizer x), QuotientGroup.mk k' = r ∧
      (descentTorus hx p₁).map (MulAut.conj k'.val).toMonoidHom =
        descentTorus hx (d.pmAct hx hxss hUpm r p₁) := by
  let d' := d.restrictFix x hx
  let μ := GSpin.map (d.fixIsoW x) d'.nondeg
  let p₂ := d.pmAct hx hxss hUpm r p₁
  set k₀ := Quotient.out r
  have hk₀ : QuotientGroup.mk k₀ = r := QuotientGroup.out_eq' r
  have h1 : p₂ = (d.pmActW hx k₀ p₁.1, d.pmActTx hUpm k₀ p₁.2) := by
    change d.pmAct hx hxss hUpm r p₁ = _
    rw [← hk₀, d.pmAct_mk]
  have hW1 : Quot.mk d'.TorusConj (Quot.out p₂.1) =
      Quot.mk d'.TorusConj
        ⟨(Quot.out p₁.1).val.map (d.pmTwist hx k₀).toMonoidHom, by
          obtain ⟨y', hy'Γ, hy'T⟩ := (Quot.out p₁.1).property
          exact ⟨d.pmTwist hx k₀ y', (d.isGammaElt_pmTwist_iff hx k₀ y').mpr hy'Γ, by
            rw [d.torusOf_pmTwist, hy'T]⟩⟩ := by
    rw [Quot.out_eq (p₂.1 : Quot d'.TorusConj), h1]
    conv_lhs => rw [← Quot.out_eq (p₁.1 : Quot d'.TorusConj)]
    rfl
  obtain ⟨a_r, ha_r⟩ := torusConj_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact hW1.symm)
  have hS1 : Quot.mk (d.TxTorusConj x U) (Quot.out p₂.2) =
      Quot.mk (d.TxTorusConj x U)
        ⟨(Quot.out p₁.2).val.map (MulAut.conj k₀.val).toMonoidHom, by
          obtain ⟨hS, u, huU, huΓ, huS⟩ := (Quot.out p₁.2).property
          refine ⟨?_, k₀.val * u * k₀.val⁻¹, hUpm k₀.val k₀.property u huU,
            d.isGammaElt_conj huΓ k₀.val, by rw [d.torusOf_conj, huS]⟩
          rintro _ ⟨z, hz, rfl⟩
          exact d.conj_mem_torusOf_of_mem_pmNormalizer k₀.property (hS hz)⟩ := by
    rw [Quot.out_eq (p₂.2 : Quot (d.TxTorusConj x U)), h1]
    conv_lhs => rw [← Quot.out_eq (p₁.2 : Quot (d.TxTorusConj x U))]
    rfl
  obtain ⟨t_r, ht_r⟩ := (d.txTorusConj_equivalence x U).eqvGen_iff.mp (Quot.eqvGen_exact hS1.symm)
  have hz_cent : μ a_r * t_r.val ∈ Subgroup.centralizer {x} := by
    rw [centralizer_eq_map_sup d.nondeg (d.fixIsoW x) d'.nondeg hxss d.fixIsoW_range]
    exact Subgroup.mul_mem_sup ⟨a_r, rfl⟩ t_r.property
  let z_r : ↥(d.pmNormalizer x) := ⟨μ a_r * t_r.val, d.centralizer_le_pmNormalizer x hz_cent⟩
  refine ⟨z_r * k₀, ?_, ?_⟩
  · rw [QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr hz_cent), one_mul, hk₀]
  · have hstep1 : (descentTorus hx p₁).map (MulAut.conj (z_r * k₀).val).toMonoidHom =
        (((Quot.out p₁.1).val.map (d.pmTwist hx k₀).toMonoidHom).map μ ⊔
          (Quot.out p₁.2).val.map (MulAut.conj k₀.val).toMonoidHom).map
          (MulAut.conj (μ a_r * t_r.val)).toMonoidHom := by
      have hk₀_step : (descentTorus hx p₁).map (MulAut.conj k₀.val).toMonoidHom =
          ((Quot.out p₁.1).val.map (d.pmTwist hx k₀).toMonoidHom).map μ ⊔
            (Quot.out p₁.2).val.map (MulAut.conj k₀.val).toMonoidHom := by
        simp only [descentTorus, Subgroup.map_sup, Subgroup.map_map]
        congr 1; congr 1
        apply MonoidHom.ext; intro b; exact (d.map_pmTwist hx k₀ b).symm
      rw [← hk₀_step, Subgroup.map_map]
      congr 1; apply MonoidHom.ext; intro b
      change (μ a_r * t_r.val * k₀.val) * b * (μ a_r * t_r.val * k₀.val)⁻¹ =
        (μ a_r * t_r.val) * (k₀.val * b * k₀.val⁻¹) * (μ a_r * t_r.val)⁻¹
      group
    have hS₁le : (Quot.out p₁.2).val.map (MulAut.conj k₀.val).toMonoidHom ≤ d.torusOf x := by
      rintro _ ⟨w, hw, rfl⟩
      exact d.conj_mem_torusOf_of_mem_pmNormalizer k₀.property ((Quot.out p₁.2).property.1 hw)
    rw [hstep1, map_conj_fixMap_mul_sup hx _ _ hS₁le a_r t_r.property, ← ha_r, ← ht_r]
    rfl

private lemma map_conj_normalizer_eq {G : Type*} [Group G] (H : Subgroup G)
    (n : ↥(Subgroup.normalizer (H : Set G))) :
    H.map (MulAut.conj n.val).toMonoidHom = H := by
  ext y
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun ⟨a, ha, hae⟩ => hae ▸ (n.property a).mp ha, fun hy => ?_⟩
  refine ⟨n.val⁻¹ * y * n.val, ?_, by group⟩
  have h1 := (n.property (n.val⁻¹ * y * n.val)).mpr
  have heq : n.val * (n.val⁻¹ * y * n.val) * n.val⁻¹ = y := by group
  rw [heq] at h1
  exact h1 hy

private lemma descentTorus_map_conj_mul {d : GGPData F} {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)) {U : Set ↥(GSpin d.QW)}
    (p₁ : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U)
    (m' : ↥(Subgroup.normalizer ((Quot.out p₁.1).val : Set ↥(GSpin (d.restrictFix x hx).QW))))
    (m_x : ↥(d.txNorm x (Quot.out p₁.2).val)) :
    (descentTorus hx p₁).map
        (MulAut.conj (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg m'.val *
          m_x.val)).toMonoidHom =
      descentTorus hx p₁ := by
  unfold descentTorus
  rw [map_conj_fixMap_mul_sup hx _ _ (Quot.out p₁.2).property.1 m'.val m_x.property.1,
    map_conj_normalizer_eq _ m',
    map_conj_normalizer_eq _ ⟨m_x.val, m_x.property.2⟩]

private lemma mem_normalizer_of_map_conj_eq {G : Type*} [Group G] {H : Subgroup G} {n : G}
    (hmap : H.map (MulAut.conj n).toMonoidHom = H) :
    n ∈ Subgroup.normalizer (H : Set G) := by
  intro z
  have hm : n * z * n⁻¹ ∈ H.map (MulAut.conj n).toMonoidHom ↔ z ∈ H := by
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact ⟨fun ⟨a, ha, hae⟩ => (mul_left_cancel (mul_right_cancel hae)) ▸ ha,
      fun hz => ⟨z, hz, rfl⟩⟩
  rw [hmap] at hm
  exact hm.symm

private lemma map_conj_descentTorus_eq {G : Type*} [Group G] {T K₁ K₂ : Subgroup G}
    {g₁ g₂ h : G} (hg₁ : T.map (MulAut.conj g₁).toMonoidHom = K₁)
    (hg₂ : T.map (MulAut.conj g₂).toMonoidHom = K₂)
    (hh : K₁.map (MulAut.conj h).toMonoidHom = K₂) :
    g₂⁻¹ * h * g₁ ∈ Subgroup.normalizer (T : Set G) := by
  apply mem_normalizer_of_map_conj_eq
  have h1 : T.map (MulAut.conj (h * g₁)).toMonoidHom = T.map (MulAut.conj g₂).toMonoidHom := by
    calc T.map (MulAut.conj (h * g₁)).toMonoidHom
        = (T.map (MulAut.conj g₁).toMonoidHom).map (MulAut.conj h).toMonoidHom := by
          rw [Subgroup.map_map]; congr 1; apply MonoidHom.ext; intro a
          change (h * g₁) * a * (h * g₁)⁻¹ = h * (g₁ * a * g₁⁻¹) * h⁻¹; group
      _ = K₂ := by rw [hg₁, hh]
      _ = T.map (MulAut.conj g₂).toMonoidHom := hg₂.symm
  have h2 := congrArg (Subgroup.map (MulAut.conj g₂⁻¹).toMonoidHom) h1
  simp only [Subgroup.map_map] at h2
  have eL : (MulAut.conj g₂⁻¹).toMonoidHom.comp (MulAut.conj (h * g₁)).toMonoidHom =
      (MulAut.conj (g₂⁻¹ * h * g₁)).toMonoidHom := by
    apply MonoidHom.ext; intro a
    change g₂⁻¹ * ((h * g₁) * a * (h * g₁)⁻¹) * g₂⁻¹⁻¹ = (g₂⁻¹ * h * g₁) * a * (g₂⁻¹ * h * g₁)⁻¹
    group
  have eR : (MulAut.conj g₂⁻¹).toMonoidHom.comp (MulAut.conj g₂).toMonoidHom = MonoidHom.id _ := by
    apply MonoidHom.ext; intro a
    change g₂⁻¹ * (g₂ * a * g₂⁻¹) * g₂⁻¹⁻¹ = a; group
  rwa [eL, eR, Subgroup.map_id] at h2

private lemma split_normalizer_of_conj_descentTorus {d : GGPData F} {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    {U : Set ↥(GSpin d.QW)}
    (p₁ : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U)
    {z : ↥(GSpin d.QW)} (hz_cent : z ∈ Subgroup.centralizer {x})
    (hz_K : (descentTorus hx p₁).map (MulAut.conj z).toMonoidHom = descentTorus hx p₁) :
    ∃ (m' : ↥(Subgroup.normalizer ((Quot.out p₁.1).val : Set ↥(GSpin (d.restrictFix x hx).QW))))
      (m_x : ↥(d.txNorm x (Quot.out p₁.2).val)),
      GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg m'.val * m_x.val = z := by
  let d' := d.restrictFix x hx
  let μ := GSpin.map (d.fixIsoW x) d'.nondeg
  rw [centralizer_eq_map_sup d.nondeg (d.fixIsoW x) d'.nondeg hxss d.fixIsoW_range] at hz_cent
  have hz_cent' : z ∈ (⊤ : Subgroup ↥(GSpin d'.QW)).map μ ⊔ d.torusOf x := by
    rwa [← MonoidHom.range_eq_map]
  obtain ⟨m', -, m_x, hm_xT, hmz⟩ := d.exists_fixMap_mul_eq_of_mem_sup hx ⊤ le_rfl hz_cent'
  have hsplit_eq : ((Quot.out p₁.1).val.map (MulAut.conj m').toMonoidHom).map μ ⊔
      (Quot.out p₁.2).val.map (MulAut.conj m_x).toMonoidHom = descentTorus hx p₁ := by
    rw [← map_conj_fixMap_mul_sup hx _ _ (Quot.out p₁.2).property.1 m' hm_xT, hmz]
    exact hz_K
  have hT'₁sc : ∀ c : Fˣ, scalarGSpin d'.QW c ∈ (Quot.out p₁.1).val := fun c => by
    obtain ⟨y', -, hy'T⟩ := (Quot.out p₁.1).property
    exact hy'T ▸ d'.scalar_mem_torusOf y' c
  have hT'₁m_sc : ∀ c : Fˣ, scalarGSpin d'.QW c ∈
      (Quot.out p₁.1).val.map (MulAut.conj m').toMonoidHom := fun c =>
    ⟨scalarGSpin d'.QW c, hT'₁sc c, by
      change m' * scalarGSpin d'.QW c * m'⁻¹ = scalarGSpin d'.QW c
      rw [(scalarGSpin_commute d'.QW c m').eq.symm, mul_inv_cancel_right]⟩
  have hS₁m_le : (Quot.out p₁.2).val.map (MulAut.conj m_x).toMonoidHom ≤ d.torusOf x := by
    rintro _ ⟨w, hw, rfl⟩
    exact (d.torusOf x).mul_mem ((d.torusOf x).mul_mem hm_xT ((Quot.out p₁.2).property.1 hw))
      ((d.torusOf x).inv_mem hm_xT)
  have hS₁m_sc : ∀ c : Fˣ, scalarGSpin d.QW c ∈
      (Quot.out p₁.2).val.map (MulAut.conj m_x).toMonoidHom := fun c =>
    ⟨scalarGSpin d.QW c, d.scalar_mem_txGammaTorus (Quot.out p₁.2) c, by
      change m_x * scalarGSpin d.QW c * m_x⁻¹ = scalarGSpin d.QW c
      rw [(scalarGSpin_commute d.QW c m_x).eq.symm, mul_inv_cancel_right]⟩
  obtain ⟨hm'T, hmxS⟩ := (d.eq_and_eq_of_map_fixMap_sup_eq hx hT'₁m_sc hT'₁sc hS₁m_le
    (Quot.out p₁.2).property.1 hS₁m_sc (d.scalar_mem_txGammaTorus (Quot.out p₁.2))).mp hsplit_eq
  exact ⟨⟨m', mem_normalizer_of_map_conj_eq hm'T⟩,
    ⟨m_x, hm_xT, mem_normalizer_of_map_conj_eq hmxS⟩, hmz⟩

private lemma mul_mem_centralizer_descentTorus {d : GGPData F} {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)) {U : Set ↥(GSpin d.QW)}
    (p₁ : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U)
    {z' : ↥(GSpin (d.restrictFix x hx).QW)}
    (hz'C : z' ∈ Subgroup.centralizer ((Quot.out p₁.1).val : Set ↥(GSpin (d.restrictFix x hx).QW)))
    {zx : ↥(GSpin d.QW)} (hzxC : zx ∈ d.txCent x (Quot.out p₁.2).val) :
    GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg z' * zx ∈
      Subgroup.centralizer (descentTorus hx p₁ : Set ↥(GSpin d.QW)) := by
  let μ := GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    d.exists_fixMap_mul_eq_of_mem_sup hx (Quot.out p₁.1).val (Quot.out p₁.2).property.1 hy
  have h1 : μ a * μ z' = μ z' * μ a := by
    rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.mp hz'C a ha]
  have h2 : b * zx = zx * b := Subgroup.mem_centralizer_iff.mp hzxC.2 b hb
  have h3 := (d.commute_fixMap_of_mem_torusOf hx hzxC.1 a).eq
  have h4 := (d.commute_fixMap_of_mem_torusOf hx ((Quot.out p₁.2).property.1 hb) z').eq
  calc (μ a * b) * (μ z' * zx)
      = μ a * (b * μ z') * zx := by group
    _ = μ a * (μ z' * b) * zx := by rw [h4]
    _ = (μ a * μ z') * (b * zx) := by group
    _ = (μ z' * μ a) * (zx * b) := by rw [h1, h2]
    _ = μ z' * (μ a * zx) * b := by group
    _ = μ z' * (zx * μ a) * b := by rw [← h3]
    _ = (μ z' * zx) * (μ a * b) := by group

private lemma mem_centralizer_split_of_mem_centralizer_descentTorus {d : GGPData F}
    {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)) {U : Set ↥(GSpin d.QW)}
    (p₁ : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U)
    {a' : ↥(GSpin (d.restrictFix x hx).QW)} {ax : ↥(GSpin d.QW)} (hax : ax ∈ d.torusOf x)
    (hZ : GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a' * ax ∈
      Subgroup.centralizer (descentTorus hx p₁ : Set ↥(GSpin d.QW))) :
    a' ∈ Subgroup.centralizer ((Quot.out p₁.1).val : Set ↥(GSpin (d.restrictFix x hx).QW)) ∧
      ax ∈ d.txCent x (Quot.out p₁.2).val := by
  let μ := GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg
  refine ⟨Subgroup.mem_centralizer_iff.mpr fun a ha => ?_, hax,
    Subgroup.mem_centralizer_iff.mpr fun b hb => ?_⟩
  · have hca := Subgroup.mem_centralizer_iff.mp hZ (μ a) (Subgroup.mem_sup_left ⟨a, ha, rfl⟩)
    have hcomm := (d.commute_fixMap_of_mem_torusOf hx hax a).eq
    apply GSpin.map_injective (d.fixIsoW x) (d.restrictFix x hx).nondeg
    rw [map_mul, map_mul]
    have h1 : μ a * μ a' * ax = μ a' * μ a * ax := by
      calc μ a * μ a' * ax = μ a * (μ a' * ax) := by group
        _ = (μ a' * ax) * μ a := hca
        _ = μ a' * (ax * μ a) := by group
        _ = μ a' * (μ a * ax) := by rw [hcomm]
        _ = μ a' * μ a * ax := by group
    exact mul_right_cancel h1
  · have hcb := Subgroup.mem_centralizer_iff.mp hZ b (Subgroup.mem_sup_right hb)
    have hcomm := (d.commute_fixMap_of_mem_torusOf hx ((Quot.out p₁.2).property.1 hb) a').eq
    have h1 : μ a' * (b * ax) = μ a' * (ax * b) := by
      calc μ a' * (b * ax) = (μ a' * b) * ax := by group
        _ = (b * μ a') * ax := by rw [← hcomm]
        _ = b * (μ a' * ax) := by group
        _ = (μ a' * ax) * b := hcb
        _ = μ a' * (ax * b) := by group
    exact mul_left_cancel h1

private lemma descentPiece_alpha_inj {d : GGPData F} {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    {U : Set ↥(GSpin d.QW)}
    (hUpm : ∀ g : ↥(GSpin d.QW), g ∈ d.pmNormalizer x → ∀ u ∈ U, g * u * g⁻¹ ∈ U)
    (hUfix : ∀ u ∈ U, u ∈ d.torusOf x → fixedSub u = fixedSub x)
    (Φ : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U → GammaClass d)
    (hΦ_pm : ∀ r p, Φ (d.pmAct hx hxss hUpm r p) = Φ p)
    (c : GammaClass d)
    (gOf : ∀ _p : {p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U // Φ p = c},
      ↥(GSpin d.QW))
    (p₁ : {p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U // Φ p = c})
    (n₁ : ↥(GSpin d.QW))
    (hgn₁ : (Quot.out c).val.map (MulAut.conj (gOf p₁ * n₁)).toMonoidHom =
      descentTorus hx p₁.val)
    (k' : d.pmQuot x → ↥(d.pmNormalizer x))
    (hk'_mk : ∀ r, QuotientGroup.mk (k' r) = r)
    (hn₂_mem : ∀ (r : d.pmQuot x)
      (m' : ↥(Subgroup.normalizer ((Quot.out p₁.val.1).val :
        Set ↥(GSpin (d.restrictFix x hx).QW))))
      (m_x : ↥(d.txNorm x (Quot.out p₁.val.2).val)),
      (gOf ⟨d.pmAct hx hxss hUpm r p₁.val, (hΦ_pm r p₁.val).trans p₁.property⟩)⁻¹ *
          ((k' r).val * (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg m'.val * m_x.val)) *
          (gOf p₁ * n₁) ∈
        Subgroup.normalizer ((Quot.out c).val : Set ↥(GSpin d.QW))) :
    let d' := d.restrictFix x hx
    let μ := GSpin.map (d.fixIsoW x) d'.nondeg
    let T := (Quot.out c).val
    let p2 : d.pmQuot x → {p : GammaClass d' × d.TxGammaClass x U // Φ p = c} :=
      fun r => ⟨d.pmAct hx hxss hUpm r p₁.val, (hΦ_pm r p₁.val).trans p₁.property⟩
    Function.Injective (fun z :
        d.pmQuot x × d'.WeylQuot (Quot.out p₁.val.1).val × d.txWeylQuot x (Quot.out p₁.val.2).val =>
      (p2 z.1, (QuotientGroup.mk ⟨(gOf (p2 z.1))⁻¹ *
        ((k' z.1).val * (μ (Quotient.out z.2.1).val * (Quotient.out z.2.2).val)) * (gOf p₁ * n₁),
        hn₂_mem z.1 (Quotient.out z.2.1) (Quotient.out z.2.2)⟩ : d.WeylQuot T))) := by
  intro d' μ T p2
  rintro ⟨r₁, w'₁, wx₁⟩ ⟨r₂, w'₂, wx₂⟩ hα
  have hp2 : p2 r₁ = p2 r₂ := congrArg Prod.fst hα
  have hw2 : (QuotientGroup.mk ⟨(gOf (p2 r₁))⁻¹ *
      ((k' r₁).val * (μ (Quotient.out w'₁).val * (Quotient.out wx₁).val)) * (gOf p₁ * n₁),
      hn₂_mem r₁ (Quotient.out w'₁) (Quotient.out wx₁)⟩ : d.WeylQuot T) =
    QuotientGroup.mk ⟨(gOf (p2 r₂))⁻¹ *
      ((k' r₂).val * (μ (Quotient.out w'₂).val * (Quotient.out wx₂).val)) * (gOf p₁ * n₁),
      hn₂_mem r₂ (Quotient.out w'₂) (Quotient.out wx₂)⟩ := congrArg Prod.snd hα
  set m'₁ := Quotient.out w'₁
  set m'₂ := Quotient.out w'₂
  set mx₁ := Quotient.out wx₁
  set mx₂ := Quotient.out wx₂
  set h₁ := (k' r₁).val * (μ m'₁.val * mx₁.val)
  set h₂ := (k' r₂).val * (μ m'₂.val * mx₂.val)
  have hZ_T : ((gOf (p2 r₁))⁻¹ * h₁ * (gOf p₁ * n₁))⁻¹ *
      ((gOf (p2 r₂))⁻¹ * h₂ * (gOf p₁ * n₁)) ∈ Subgroup.centralizer (T : Set ↥(GSpin d.QW)) :=
    Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp (Quotient.exact hw2))
  rw [hp2] at hZ_T
  have hZ_K : h₁⁻¹ * h₂ ∈ Subgroup.centralizer (descentTorus hx p₁.val : Set ↥(GSpin d.QW)) := by
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    rw [← hgn₁] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    have hca := Subgroup.mem_centralizer_iff.mp hZ_T a ha
    have heq : ((gOf (p2 r₂))⁻¹ * h₁ * (gOf p₁ * n₁))⁻¹ *
        ((gOf (p2 r₂))⁻¹ * h₂ * (gOf p₁ * n₁)) =
        (gOf p₁ * n₁)⁻¹ * (h₁⁻¹ * h₂) * (gOf p₁ * n₁) := by group
    rw [heq] at hca
    have hc := congrArg (fun v => (gOf p₁ * n₁) * v * (gOf p₁ * n₁)⁻¹) hca
    simpa [MulAut.conj_apply, mul_assoc] using hc
  have hZ_x : h₁⁻¹ * h₂ ∈ Subgroup.centralizer {x} := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact (Subgroup.mem_centralizer_iff.mp hZ_K x
      (Subgroup.mem_sup_right (d.mem_txGammaTorus_self hUfix (Quot.out p₁.val.2)))).symm
  have hm₁_cent : μ m'₁.val * mx₁.val ∈ Subgroup.centralizer {x} := by
    rw [centralizer_eq_map_sup d.nondeg (d.fixIsoW x) d'.nondeg hxss d.fixIsoW_range]
    exact Subgroup.mul_mem_sup ⟨m'₁.val, rfl⟩ mx₁.property.1
  have hm₂_cent : μ m'₂.val * mx₂.val ∈ Subgroup.centralizer {x} := by
    rw [centralizer_eq_map_sup d.nondeg (d.fixIsoW x) d'.nondeg hxss d.fixIsoW_range]
    exact Subgroup.mul_mem_sup ⟨m'₂.val, rfl⟩ mx₂.property.1
  have hr_eq : r₁ = r₂ := by
    have hk12 : (k' r₁)⁻¹ * k' r₂ ∈ (Subgroup.centralizer {x}).subgroupOf (d.pmNormalizer x) := by
      rw [Subgroup.mem_subgroupOf]
      have e : ((k' r₁)⁻¹ * k' r₂ : ↥(d.pmNormalizer x)).val =
          (μ m'₁.val * mx₁.val) * (h₁⁻¹ * h₂) * (μ m'₂.val * mx₂.val)⁻¹ := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, h₁, h₂]; group
      rw [e]
      exact (Subgroup.centralizer {x}).mul_mem
        ((Subgroup.centralizer {x}).mul_mem hm₁_cent hZ_x)
        ((Subgroup.centralizer {x}).inv_mem hm₂_cent)
    rw [← hk'_mk r₁, ← hk'_mk r₂]
    exact QuotientGroup.eq.mpr hk12
  subst hr_eq
  have hZ_mm : μ (m'₁.val⁻¹ * m'₂.val) * (mx₁.val⁻¹ * mx₂.val) ∈
      Subgroup.centralizer (descentTorus hx p₁.val : Set ↥(GSpin d.QW)) := by
    have hcomm' := (d.commute_fixMap_of_mem_torusOf hx
      ((d.torusOf x).inv_mem mx₁.property.1) (m'₁.val⁻¹ * m'₂.val)).eq
    have e : h₁⁻¹ * h₂ = μ (m'₁.val⁻¹ * m'₂.val) * (mx₁.val⁻¹ * mx₂.val) := by
      simp only [h₁, h₂, map_mul, map_inv]
      calc (μ m'₁.val * mx₁.val)⁻¹ * (k' r₁).val⁻¹ * ((k' r₁).val * (μ m'₂.val * mx₂.val))
          = mx₁.val⁻¹ * ((μ m'₁.val)⁻¹ * μ m'₂.val) * mx₂.val := by group
        _ = ((μ m'₁.val)⁻¹ * μ m'₂.val) * mx₁.val⁻¹ * mx₂.val := by
            rw [← map_inv, ← map_mul, hcomm', map_mul, map_inv]
        _ = (μ m'₁.val)⁻¹ * μ m'₂.val * (mx₁.val⁻¹ * mx₂.val) := by group
    rwa [← e]
  obtain ⟨hC', hCx⟩ := mem_centralizer_split_of_mem_centralizer_descentTorus hx p₁.val
    ((d.torusOf x).mul_mem ((d.torusOf x).inv_mem mx₁.property.1) mx₂.property.1) hZ_mm
  have hw'_eq : w'₁ = w'₂ := by
    rw [← QuotientGroup.out_eq' w'₁, ← QuotientGroup.out_eq' w'₂]
    exact QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr hC')
  have hwx_eq : wx₁ = wx₂ := by
    rw [← QuotientGroup.out_eq' wx₁, ← QuotientGroup.out_eq' wx₂]
    exact QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr hCx)
  exact Prod.ext rfl (Prod.ext hw'_eq hwx_eq)

private lemma descentPiece_alpha_surj {d : GGPData F} {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    {U : Set ↥(GSpin d.QW)}
    (hUpm : ∀ g : ↥(GSpin d.QW), g ∈ d.pmNormalizer x → ∀ u ∈ U, g * u * g⁻¹ ∈ U)
    (Φ : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U → GammaClass d)
    (hΦ_pm : ∀ r p, Φ (d.pmAct hx hxss hUpm r p) = Φ p)
    (c : GammaClass d)
    (gOf : ∀ _p : {p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U // Φ p = c},
      ↥(GSpin d.QW))
    (p₁ p₂ : {p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U // Φ p = c})
    (n₁ : ↥(GSpin d.QW)) (w₂ : d.WeylQuot (Quot.out c).val)
    (hgn₁ : (Quot.out c).val.map (MulAut.conj (gOf p₁ * n₁)).toMonoidHom =
      descentTorus hx p₁.val)
    (hgn₂ : (Quot.out c).val.map (MulAut.conj (gOf p₂ * (Quotient.out w₂).val)).toMonoidHom =
      descentTorus hx p₂.val)
    (hk : (gOf p₂ * (Quotient.out w₂).val) * (gOf p₁ * n₁)⁻¹ ∈ d.pmNormalizer x)
    (k' : d.pmQuot x → ↥(d.pmNormalizer x))
    (hk'_mk : ∀ r, QuotientGroup.mk (k' r) = r)
    (hk'_map : ∀ r, (descentTorus hx p₁.val).map (MulAut.conj (k' r).val).toMonoidHom =
      descentTorus hx (d.pmAct hx hxss hUpm r p₁.val))
    (hn₂_mem : ∀ (r : d.pmQuot x)
      (m' : ↥(Subgroup.normalizer ((Quot.out p₁.val.1).val :
        Set ↥(GSpin (d.restrictFix x hx).QW))))
      (m_x : ↥(d.txNorm x (Quot.out p₁.val.2).val)),
      (gOf ⟨d.pmAct hx hxss hUpm r p₁.val, (hΦ_pm r p₁.val).trans p₁.property⟩)⁻¹ *
          ((k' r).val * (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg m'.val * m_x.val)) *
          (gOf p₁ * n₁) ∈
        Subgroup.normalizer ((Quot.out c).val : Set ↥(GSpin d.QW))) :
    let d' := d.restrictFix x hx
    let μ := GSpin.map (d.fixIsoW x) d'.nondeg
    let T := (Quot.out c).val
    let p2 : d.pmQuot x → {p : GammaClass d' × d.TxGammaClass x U // Φ p = c} :=
      fun r => ⟨d.pmAct hx hxss hUpm r p₁.val, (hΦ_pm r p₁.val).trans p₁.property⟩
    ∃ (r : d.pmQuot x) (w' : d'.WeylQuot (Quot.out p₁.val.1).val)
      (wx : d.txWeylQuot x (Quot.out p₁.val.2).val),
      p2 r = p₂ ∧
      (QuotientGroup.mk ⟨(gOf (p2 r))⁻¹ *
        ((k' r).val * (μ (Quotient.out w').val * (Quotient.out wx).val)) * (gOf p₁ * n₁),
        hn₂_mem r (Quotient.out w') (Quotient.out wx)⟩ : d.WeylQuot T) = w₂ := by
  intro d' μ T p2
  set n₂ := (Quotient.out w₂ : ↥(Subgroup.normalizer (T : Set ↥(GSpin d.QW)))).val
  set kval := (gOf p₂ * n₂) * (gOf p₁ * n₁)⁻¹
  have hkK : (descentTorus hx p₁.val).map (MulAut.conj kval).toMonoidHom =
      descentTorus hx p₂.val := by
    rw [← hgn₁, ← hgn₂, Subgroup.map_map]
    congr 1; apply MonoidHom.ext; intro a
    change kval * ((gOf p₁ * n₁) * a * (gOf p₁ * n₁)⁻¹) * kval⁻¹ =
      (gOf p₂ * n₂) * a * (gOf p₂ * n₂)⁻¹
    simp only [kval]; group
  set r : d.pmQuot x := QuotientGroup.mk ⟨kval, hk⟩
  have hp2_val : d.pmAct hx hxss hUpm r p₁.val = p₂.val :=
    (pmAct_eq_of_conj_sup_eq hx hxss hUpm p₁.val p₂.val ⟨kval, hk⟩ hkK).symm
  have hp2_eq : p2 r = p₂ := Subtype.ext hp2_val
  have hz_cent : (k' r).val⁻¹ * kval ∈ Subgroup.centralizer {x} :=
    Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp (hk'_mk r))
  have hz_K : (descentTorus hx p₁.val).map (MulAut.conj ((k' r).val⁻¹ * kval)).toMonoidHom =
      descentTorus hx p₁.val := by
    have h1 : (descentTorus hx p₁.val).map (MulAut.conj kval).toMonoidHom =
        (descentTorus hx p₁.val).map (MulAut.conj (k' r).val).toMonoidHom := by
      rw [hkK, hk'_map r, hp2_val]
    have h2 := congrArg (Subgroup.map (MulAut.conj (k' r).val⁻¹).toMonoidHom) h1
    simp only [Subgroup.map_map] at h2
    have eL : (MulAut.conj (k' r).val⁻¹).toMonoidHom.comp (MulAut.conj kval).toMonoidHom =
        (MulAut.conj ((k' r).val⁻¹ * kval)).toMonoidHom := by
      apply MonoidHom.ext; intro a
      change (k' r).val⁻¹ * (kval * a * kval⁻¹) * (k' r).val⁻¹⁻¹ =
        ((k' r).val⁻¹ * kval) * a * ((k' r).val⁻¹ * kval)⁻¹; group
    have eR : (MulAut.conj (k' r).val⁻¹).toMonoidHom.comp (MulAut.conj (k' r).val).toMonoidHom =
        MonoidHom.id _ := by
      apply MonoidHom.ext; intro a
      change (k' r).val⁻¹ * ((k' r).val * a * (k' r).val⁻¹) * (k' r).val⁻¹⁻¹ = a; group
    rwa [eL, eR, Subgroup.map_id] at h2
  obtain ⟨m', m_x, hmz⟩ := split_normalizer_of_conj_descentTorus hx hxss p₁.val hz_cent hz_K
  let w' : d'.WeylQuot (Quot.out p₁.val.1).val := QuotientGroup.mk m'
  let wx : d.txWeylQuot x (Quot.out p₁.val.2).val := QuotientGroup.mk m_x
  refine ⟨r, w', wx, hp2_eq, ?_⟩
  rw [← QuotientGroup.out_eq' w₂]
  refine QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr ?_)
  obtain ⟨z', hz'⟩ := QuotientGroup.mk_out_eq_mul
    ((Subgroup.centralizer ((Quot.out p₁.val.1).val : Set ↥(GSpin d'.QW))).subgroupOf
      (Subgroup.normalizer ((Quot.out p₁.val.1).val : Set ↥(GSpin d'.QW)))) m'
  obtain ⟨zx, hzx⟩ := QuotientGroup.mk_out_eq_mul
    ((d.txCent x (Quot.out p₁.val.2).val).subgroupOf (d.txNorm x (Quot.out p₁.val.2).val)) m_x
  have hprod_out : (k' r).val * (μ (Quotient.out w').val * (Quotient.out wx).val) =
      kval * (μ z'.val.val * zx.val.val) := by
    have hm'o : (Quotient.out w').val = m'.val * z'.val.val := by
      simpa [w'] using congrArg Subtype.val hz'
    have hmxo : (Quotient.out wx).val = m_x.val * zx.val.val := by
      simpa [wx] using congrArg Subtype.val hzx
    have hcomm := (d.commute_fixMap_of_mem_torusOf hx m_x.property.1 z'.val.val).eq
    have hkz : (k' r).val * (μ m'.val * m_x.val) = kval := by rw [hmz]; group
    rw [hm'o, hmxo, map_mul]
    calc (k' r).val * (μ m'.val * μ z'.val.val * (m_x.val * zx.val.val))
        = (k' r).val * (μ m'.val * (μ z'.val.val * m_x.val) * zx.val.val) := by group
      _ = (k' r).val * (μ m'.val * (m_x.val * μ z'.val.val) * zx.val.val) := by rw [← hcomm]
      _ = ((k' r).val * (μ m'.val * m_x.val)) * (μ z'.val.val * zx.val.val) := by group
      _ = kval * (μ z'.val.val * zx.val.val) := by rw [hkz]
  have hzk := mul_mem_centralizer_descentTorus hx p₁.val
    (Subgroup.mem_subgroupOf.mp z'.property) (Subgroup.mem_subgroupOf.mp zx.property)
  rw [Subgroup.mem_centralizer_iff]
  intro a ha
  have hca := Subgroup.mem_centralizer_iff.mp hzk
    ((gOf p₁ * n₁) * a * (gOf p₁ * n₁)⁻¹)
    (hgn₁ ▸ ⟨a, ha, rfl⟩)
  change a * (((gOf (p2 r))⁻¹ *
      ((k' r).val * (μ (Quotient.out w').val * (Quotient.out wx).val)) *
      (gOf p₁ * n₁))⁻¹ * n₂) =
    (((gOf (p2 r))⁻¹ *
      ((k' r).val * (μ (Quotient.out w').val * (Quotient.out wx).val)) *
      (gOf p₁ * n₁))⁻¹ * n₂) * a
  rw [hprod_out, hp2_eq]
  have hsimp : ((gOf p₂)⁻¹ * (kval * (μ z'.val.val * zx.val.val)) * (gOf p₁ * n₁))⁻¹ * n₂ =
      (gOf p₁ * n₁)⁻¹ * (μ z'.val.val * zx.val.val)⁻¹ * (gOf p₁ * n₁) := by
    simp only [kval]; group
  rw [hsimp]
  have hca' : ((gOf p₁ * n₁) * a * (gOf p₁ * n₁)⁻¹) * (μ z'.val.val * zx.val.val)⁻¹ =
      (μ z'.val.val * zx.val.val)⁻¹ * ((gOf p₁ * n₁) * a * (gOf p₁ * n₁)⁻¹) := by
    have := congrArg (fun v => (μ z'.val.val * zx.val.val)⁻¹ * v * (μ z'.val.val * zx.val.val)⁻¹)
      hca.symm
    simpa [μ, mul_assoc] using this
  have hfinal := congrArg (fun v => (gOf p₁ * n₁)⁻¹ * v * (gOf p₁ * n₁)) hca'
  simpa [mul_assoc] using hfinal

/-- **Exact overlap bijection**: for `c ∈ GammaClass d`, `T = (Quot.out c).val`, and any
`q ∈ T/A` with `q ∈ P(g_{p₁}, w₁)`, there is a bijection
`C_x × W'(T'_{p₁}) × W_{T_x}(S_{p₁}) ≃ {(p₂, w₂) ∈ Φ⁻¹(c) × W(T) | q ∈ P(g_{p₂}, w₂)}`,
and every `(p₂, w₂)` in the right-hand set has the same Weyl cardinalities `|W'(p₂.1)| = |W'(p₁.1)|`
and `|W_{T_x}(p₂.2)| = |W_{T_x}(p₁.2)|`. -/
theorem equiv_pmQuot_prod_weyl_of_mem_descentPiece
    {ω' : Set ↥(d.restrictFix x hx).G} {U : Set ↥(GSpin d.QW)} {Ω : Set ↥d.G}
    (hD : d.DescentDomainProps hx ω' U Ω)
    (Φ : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U → GammaClass d)
    (hΦ_pm : ∀ r p, Φ (d.pmAct hx hD.hxss hD.hUpm r p) = Φ p)
    (c : GammaClass d)
    (gOf : ∀ _p : {p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U // Φ p = c},
      ↥(GSpin d.QW))
    (hgOf : ∀ p, (Quot.out p.val.1).val.map
        (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ (Quot.out p.val.2).val =
      (Quot.out c).val.map (MulAut.conj (gOf p)).toMonoidHom)
    (q : d.TorusQuot (Quot.out c).val)
    (p₁ : {p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U // Φ p = c})
    (w₁ : d.WeylQuot (Quot.out c).val)
    (hq₁ : q ∈ d.descentPiece hx ω' U (Quot.out c).val (gOf p₁) w₁) :
    (∀ p₂ : {p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U // Φ p = c},
      ∀ w₂ : d.WeylQuot (Quot.out c).val,
      q ∈ d.descentPiece hx ω' U (Quot.out c).val (gOf p₂) w₂ →
      weylCard (d.restrictFix x hx) p₂.val.1 = weylCard (d.restrictFix x hx) p₁.val.1 ∧
        d.txWeylCard x U p₂.val.2 = d.txWeylCard x U p₁.val.2) ∧
    Nonempty ((d.pmQuot x ×
        (d.restrictFix x hx).WeylQuot (Quot.out p₁.val.1).val ×
        d.txWeylQuot x (Quot.out p₁.val.2).val) ≃
      {pair : {p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U // Φ p = c} ×
          d.WeylQuot (Quot.out c).val //
        q ∈ d.descentPiece hx ω' U (Quot.out c).val (gOf pair.1) pair.2}) := by
  classical
  have hxss := hD.hxss
  have hUsc := hD.hUsc
  have hUpm := hD.hUpm
  have hUfix := hD.hUfix
  have htw := hD.htw
  have hrig := hD.hrig
  let d' := d.restrictFix x hx
  let Fc := {p : GammaClass d' × d.TxGammaClass x U // Φ p = c}
  let T := (Quot.out c).val
  let μ := GSpin.map (d.fixIsoW x) d'.nondeg
  let t := (Quotient.out q : ↥T)
  let n₁ := (Quotient.out w₁ : ↥(Subgroup.normalizer (T : Set ↥(GSpin d.QW)))).val
  have hgOf' : ∀ p : Fc, T.map (MulAut.conj (gOf p)).toMonoidHom = descentTorus hx p.val :=
    fun p => (hgOf p).symm
  have hgn_map : ∀ (p : Fc) (w : d.WeylQuot T),
      T.map (MulAut.conj (gOf p * (Quotient.out w).val)).toMonoidHom =
        descentTorus hx p.val := fun p w => by
    calc T.map (MulAut.conj (gOf p * (Quotient.out w).val)).toMonoidHom
        = (T.map (MulAut.conj (Quotient.out w).val).toMonoidHom).map
            (MulAut.conj (gOf p)).toMonoidHom := by
          rw [Subgroup.map_map]; congr 1; apply MonoidHom.ext; intro a
          change (gOf p * (Quotient.out w).val) * a * (gOf p * (Quotient.out w).val)⁻¹ =
            gOf p * ((Quotient.out w).val * a * (Quotient.out w).val⁻¹) * (gOf p)⁻¹
          group
      _ = T.map (MulAut.conj (gOf p)).toMonoidHom := by
          rw [map_conj_normalizer_eq T (Quotient.out w)]
      _ = descentTorus hx p.val := hgOf' p
  have hmem_iff : ∀ (p₂ : Fc) (w₂ : d.WeylQuot T),
      q ∈ d.descentPiece hx ω' U T (gOf p₂) w₂ ↔
        (gOf p₂ * (Quotient.out w₂).val) * (gOf p₁ * n₁)⁻¹ ∈ d.pmNormalizer x := fun p₂ w₂ => by
    have h1 : (gOf p₂ * (Quotient.out w₂).val) * t.val * (gOf p₂ * (Quotient.out w₂).val)⁻¹ =
        ((gOf p₂ * (Quotient.out w₂).val) * (gOf p₁ * n₁)⁻¹) *
        ((gOf p₁ * n₁) * t.val * (gOf p₁ * n₁)⁻¹) *
        ((gOf p₂ * (Quotient.out w₂).val) * (gOf p₁ * n₁)⁻¹)⁻¹ := by group
    change (gOf p₂ * (Quotient.out w₂).val) * t.val * (gOf p₂ * (Quotient.out w₂).val)⁻¹ ∈
      d.descentDomain hx ω' U ↔ _
    rw [h1]
    exact d.conj_mem_descentDomain_iff_mem_pmNormalizer hx hUpm htw hrig hq₁ _
  have hconst : ∀ p₂ : Fc, ∀ w₂ : d.WeylQuot T,
      q ∈ d.descentPiece hx ω' U T (gOf p₂) w₂ →
      weylCard d' p₂.val.1 = weylCard d' p₁.val.1 ∧
        d.txWeylCard x U p₂.val.2 = d.txWeylCard x U p₁.val.2 := by
    intro p₂ w₂ hq₂
    set kval := (gOf p₂ * (Quotient.out w₂).val) * (gOf p₁ * n₁)⁻¹
    have hk : kval ∈ d.pmNormalizer x := (hmem_iff p₂ w₂).mp hq₂
    have hkK : (descentTorus hx p₁.val).map (MulAut.conj kval).toMonoidHom =
        descentTorus hx p₂.val := by
      rw [← hgn_map p₁ w₁, ← hgn_map p₂ w₂, Subgroup.map_map]
      congr 1; apply MonoidHom.ext; intro z
      change kval * ((gOf p₁ * n₁) * z * (gOf p₁ * n₁)⁻¹) * kval⁻¹ =
        (gOf p₂ * (Quotient.out w₂).val) * z * (gOf p₂ * (Quotient.out w₂).val)⁻¹
      simp only [kval]; group
    rw [pmAct_eq_of_conj_sup_eq hx hxss hUpm p₁.val p₂.val ⟨kval, hk⟩ hkK]
    exact ⟨d.weylCard_pmAct_fst hx hxss hUpm _ p₁.val,
      d.txWeylCard_pmAct_snd hx hxss hUpm _ p₁.val⟩
  refine ⟨hconst, ?_⟩
  let p2 : d.pmQuot x → Fc := fun r =>
    ⟨d.pmAct hx hxss hUpm r p₁.val, (hΦ_pm r p₁.val).trans p₁.property⟩
  choose k' hk'_mk hk'_map using fun r => exists_pmNormalizer_map_sup hx hxss hUpm p₁.val r
  have hn₂_mem : ∀ (r : d.pmQuot x)
      (m' : ↥(Subgroup.normalizer ((Quot.out p₁.val.1).val : Set ↥(GSpin d'.QW))))
      (m_x : ↥(d.txNorm x (Quot.out p₁.val.2).val)),
      (gOf (p2 r))⁻¹ * ((k' r).val * (μ m'.val * m_x.val)) * (gOf p₁ * n₁) ∈
        Subgroup.normalizer (T : Set ↥(GSpin d.QW)) := fun r m' m_x => by
    refine map_conj_descentTorus_eq (hgn_map p₁ w₁) (hgOf' (p2 r)) ?_
    calc (descentTorus hx p₁.val).map
            (MulAut.conj ((k' r).val * (μ m'.val * m_x.val))).toMonoidHom
        = ((descentTorus hx p₁.val).map
            (MulAut.conj (μ m'.val * m_x.val)).toMonoidHom).map
            (MulAut.conj (k' r).val).toMonoidHom := by
          rw [Subgroup.map_map]; congr 1; apply MonoidHom.ext; intro a
          change ((k' r).val * (μ m'.val * m_x.val)) * a *
              ((k' r).val * (μ m'.val * m_x.val))⁻¹ =
            (k' r).val * ((μ m'.val * m_x.val) * a * (μ m'.val * m_x.val)⁻¹) * (k' r).val⁻¹
          group
      _ = descentTorus hx (p2 r).val := by
          rw [descentTorus_map_conj_mul hx p₁.val m' m_x, hk'_map r]
  let α_fun : d.pmQuot x × d'.WeylQuot (Quot.out p₁.val.1).val ×
      d.txWeylQuot x (Quot.out p₁.val.2).val →
      {pair : Fc × d.WeylQuot T // q ∈ d.descentPiece hx ω' U T (gOf pair.1) pair.2} :=
    fun ⟨r, w', w_x⟩ =>
      let m' := Quotient.out w'
      let m_x := Quotient.out w_x
      let n₂ : ↥(Subgroup.normalizer (T : Set ↥(GSpin d.QW))) :=
        ⟨(gOf (p2 r))⁻¹ * ((k' r).val * (μ m'.val * m_x.val)) * (gOf p₁ * n₁), hn₂_mem r m' m_x⟩
      ⟨(p2 r, QuotientGroup.mk n₂), by
        rw [← QuotientGroup.out_eq' q, d.mem_descentPiece_iff hx hUsc (gOf (p2 r)) n₂ t]
        have heq : (gOf (p2 r) * n₂.val) * t.val * (gOf (p2 r) * n₂.val)⁻¹ =
            ((k' r).val * (μ m'.val * m_x.val)) * ((gOf p₁ * n₁) * t.val * (gOf p₁ * n₁)⁻¹) *
            ((k' r).val * (μ m'.val * m_x.val))⁻¹ := by
          simp only [n₂]; group
        rw [heq]
        have hcent_m : μ m'.val * m_x.val ∈ Subgroup.centralizer {x} := by
          rw [centralizer_eq_map_sup d.nondeg (d.fixIsoW x) d'.nondeg hxss d.fixIsoW_range]
          exact Subgroup.mul_mem_sup ⟨m'.val, rfl⟩ m_x.property.1
        have hpm : (k' r).val * (μ m'.val * m_x.val) ∈ d.pmNormalizer x :=
          (d.pmNormalizer x).mul_mem (k' r).property (d.centralizer_le_pmNormalizer x hcent_m)
        exact d.conj_mem_descentDomain_of_mem_pmNormalizer hx hUpm htw hpm hq₁⟩
  refine ⟨Equiv.ofBijective α_fun ⟨?_, ?_⟩⟩
  · intro a b hab
    exact descentPiece_alpha_inj hx hxss hUpm hUfix Φ hΦ_pm c gOf p₁ n₁ (hgn_map p₁ w₁) k'
      hk'_mk hn₂_mem (congrArg Subtype.val hab)
  · rintro ⟨⟨p₂, w₂⟩, hq₂⟩
    obtain ⟨r, w', wx, hp2, hw2⟩ := descentPiece_alpha_surj hx hxss hUpm Φ hΦ_pm c gOf p₁ p₂
      n₁ w₂ (hgn_map p₁ w₁) (hgn_map p₂ w₂) ((hmem_iff p₂ w₂).mp hq₂) k' hk'_mk hk'_map hn₂_mem
    exact ⟨(r, w', wx), Subtype.ext (Prod.ext hp2 hw2)⟩

private lemma sum_ite_const_inv_eq_one {α β γ : Type*} [Fintype α] [Fintype β]
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] (w : α → β → ℕ) (M : ℕ) (hM : 0 < M)
    (hw : ∀ a b, P a b → w a b = M)
    (he : Nonempty (γ ≃ {pair : α × β // P pair.1 pair.2}))
    (hcard : Nat.card γ = M) :
    ∑ a : α, ∑ b : β, (if P a b then ((w a b : ℕ) : ℂ)⁻¹ else 0) = 1 := by
  obtain ⟨e⟩ := he
  have hsub : Nat.card {pair : α × β // P pair.1 pair.2} = M :=
    (Nat.card_congr e).symm.trans hcard
  rw [← Fintype.sum_prod_type']
  have hcongr : ∀ pair : α × β,
      (if P pair.1 pair.2 then ((w pair.1 pair.2 : ℕ) : ℂ)⁻¹ else 0) =
      if P pair.1 pair.2 then (M : ℂ)⁻¹ else 0 := fun pair => by
    split_ifs with hp
    · rw [hw pair.1 pair.2 hp]
    · rfl
  simp_rw [hcongr]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hfcard : (Finset.univ.filter fun pair : α × β => P pair.1 pair.2).card = M := by
    rw [← hsub, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hfcard]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM.ne')

/-- **Pointwise partition-of-unity weight identity on `T/A`**: for every `q ∈ T/A` with
`out q ∈ T_♮` and `diag (out q) ∈ Ω`,
`∑_{p ∈ Φ⁻¹(c)} ∑_{w ∈ W(T)} 1_{q ∈ P(g_p, w)} · (|C_x| · |W'(p.1)| · |W_{T_x}(p.2)|)⁻¹ = 1`. -/
theorem sum_weight_descentPiece_eq_one
    {ω' : Set ↥(d.restrictFix x hx).G} {U : Set ↥(GSpin d.QW)} {Ω : Set ↥d.G}
    (hD : d.DescentDomainProps hx ω' U Ω)
    (Φ : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U → GammaClass d)
    (hΦ_mk : ∀ (T' : (d.restrictFix x hx).GammaTorus) (S : d.TxGammaTorus x U)
      (hΓ : ∃ y, d.IsGammaElt y ∧ d.torusOf y =
        T'.val.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S.val),
      Φ (Quot.mk (d.restrictFix x hx).TorusConj T', Quot.mk (d.TxTorusConj x U) S) =
        Quot.mk d.TorusConj ⟨T'.val.map
          (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S.val, hΓ⟩)
    (hΦ_pm : ∀ r p, Φ (d.pmAct hx hD.hxss hD.hUpm r p) = Φ p)
    (c : GammaClass d)
    (gOf : ∀ _p : {p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U // Φ p = c},
      ↥(GSpin d.QW))
    (hgOf : ∀ p, (Quot.out p.val.1).val.map
        (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ (Quot.out p.val.2).val =
      (Quot.out c).val.map (MulAut.conj (gOf p)).toMonoidHom)
    [Fintype {p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U // Φ p = c}]
    [Fintype (d.WeylQuot (Quot.out c).val)]
    (q : d.TorusQuot (Quot.out c).val)
    [∀ p w, Decidable (q ∈ d.descentPiece hx ω' U (Quot.out c).val (gOf p) w)]
    (hqΓ : d.IsGammaElt ((Quotient.out q : ↥(Quot.out c).val) : ↥(GSpin d.QW)))
    (hqT : d.torusOf ((Quotient.out q : ↥(Quot.out c).val) : ↥(GSpin d.QW)) = (Quot.out c).val)
    (hqΩ : d.diag ((Quotient.out q : ↥(Quot.out c).val) : ↥(GSpin d.QW)) ∈ Ω) :
    ∑ p : {p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U // Φ p = c},
      ∑ w : d.WeylQuot (Quot.out c).val,
        (if q ∈ d.descentPiece hx ω' U (Quot.out c).val (gOf p) w then
          ((Nat.card (d.pmQuot x) * weylCard (d.restrictFix x hx) p.val.1 *
            d.txWeylCard x U p.val.2 : ℕ) : ℂ)⁻¹
        else 0) = 1 := by
  obtain ⟨p₁, w₁, hq₁⟩ := d.exists_mem_descentPiece_of_mem_Ω hx hD Φ hΦ_mk c gOf hgOf q hqΓ
    hqT hqΩ
  obtain ⟨hconst, he⟩ := d.equiv_pmQuot_prod_weyl_of_mem_descentPiece hx hD Φ hΦ_pm c gOf hgOf q
    p₁ w₁ hq₁
  let M := Nat.card (d.pmQuot x) * weylCard (d.restrictFix x hx) p₁.val.1 *
    d.txWeylCard x U p₁.val.2
  have hM_pos : 0 < M := by
    refine Nat.mul_pos (Nat.mul_pos (d.natCard_pmQuot_pos x) ?_) (d.txWeylCard_pos p₁.val.2)
    obtain ⟨y', hy'Γ, hy'T⟩ := (Quot.out p₁.val.1).property
    change 0 < weylCardOf (d.restrictFix x hx) (Quot.out p₁.val.1).val
    rw [← hy'T]; exact weylCardOf_pos hy'Γ
  have hcard : Nat.card (d.pmQuot x ×
      (d.restrictFix x hx).WeylQuot (Quot.out p₁.val.1).val ×
      d.txWeylQuot x (Quot.out p₁.val.2).val) = M := by
    rw [Nat.card_prod, Nat.card_prod, ← mul_assoc]
    rfl
  exact sum_ite_const_inv_eq_one
    (fun p w => q ∈ d.descentPiece hx ω' U (Quot.out c).val (gOf p) w)
    (fun p _ => Nat.card (d.pmQuot x) * weylCard (d.restrictFix x hx) p.val.1 *
      d.txWeylCard x U p.val.2)
    M hM_pos (fun p w hp => by obtain ⟨h1, h2⟩ := hconst p w hp; rw [h1, h2]) he hcard

end ExactWeightBijection

end GGPData

end GSpinGGP
