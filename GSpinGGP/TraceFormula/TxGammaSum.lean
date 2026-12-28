/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.CentralizerSymmetry
import GSpinGGP.TraceFormula.TxGammaElliptic

/-!
# The sum over `Γ`-tori of `T_x` near `x` and the sum over elliptic maximal tori

Two sums over conjugacy classes of tori in `T_x = torusOf x` occur in the geometric side at a
semisimple `x`:

* over `TxGammaClass x U`: classes of tori `T_u ⊆ T_x`, `u ∈ U ∩ Γ(G,H)`, as in the semisimple
  descent of `m_geom` (`IsGeomDescentDomain.mGeomS_descent`);
* over `TxEllTorusClass x`: classes of elliptic maximal tori of `T_x`, as in the Weyl integration
  formula on `T_x`.

`tsum_txGammaClass_eq_tsum_txEllTorusClass` identifies them for a function `φ` on `T_x(F)` invariant
under `F^×` and conjugation and supported in the elliptic regular elements of `U`: the first set of
classes injects into the second, and `φ` vanishes on the elliptic maximal tori off the image
(`inf_centralizer_eq_torusOf_of_commute`).
-/

noncomputable section

open MeasureTheory

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

/-- `T_x(F)`-conjugacy of elliptic maximal tori is an equivalence relation.

Unified (any local field). -/
theorem txEllTorusConj_equivalence (d : GGPData F) (x : ↥(GSpin d.QW)) :
    Equivalence (d.TxEllTorusConj x) :=
  equivalence_exists_map_conj (d.torusOf x) Subtype.val

variable [IsUltrametricDist F] {d : GGPData F} {x : ↥(GSpin d.QW)}

/-- The term `|W_{T_x}(S)|⁻¹ ∫_{S/F^×} φ` of a torus `S ⊆ T_x`. -/
private def txTorusTerm (φ : ↥(d.torusOf x) → ℂ) (S : Subgroup ↥(GSpin d.QW)) : ℂ :=
  letI : MeasurableSpace (d.TorusQuot S) := borel _
  haveI : BorelSpace (d.TorusQuot S) := ⟨rfl⟩
  ((d.txWeylCardOf x S : ℂ))⁻¹ * ∫ q : d.TorusQuot S,
    d.txExt x φ ((Quotient.out q : ↥S) : ↥(GSpin d.QW)) ∂(probHaar _)

/-- `txTorusTerm` depends only on the `T_x(F)`-conjugacy class of `S`. -/
private theorem txTorusTerm_map_conj {φ : ↥(d.torusOf x) → ℂ}
    (hφF : ∀ (c : Fˣ) t, φ (d.txScalar x c * t) = φ t) (hφc : ∀ s t, φ (s * t * s⁻¹) = φ t)
    {S : Subgroup ↥(GSpin d.QW)} (hS : S ≤ d.torusOf x) (t : ↥(d.torusOf x)) :
    txTorusTerm φ (S.map (MulAut.conj (t : ↥(GSpin d.QW))).toMonoidHom) = txTorusTerm φ S := by
  unfold txTorusTerm
  rw [d.txWeylCardOf_map_conj_pmNormalizer (d.torusOf_le_pmNormalizer t.2) S,
    d.integral_torusQuot_conj_eq S (t : ↥(GSpin d.QW)) (d.txExt x φ) fun s hs c => ?_]
  · congr 1
    refine integral_congr_ae (.of_forall fun q => ?_)
    have h := d.txExt_of_mem φ (t * ⟨_, hS (Quotient.out q : ↥S).2⟩ * t⁻¹)
    rw [hφc, ← txExt_of_mem φ] at h
    exact h
  · obtain ⟨s₀, hs₀, rfl⟩ := hs
    have hsT : t * ⟨s₀, hS hs₀⟩ * t⁻¹ ∈ (⊤ : Subgroup ↥(d.torusOf x)) := trivial
    have h := d.txExt_of_mem φ (d.txScalar x c * (t * ⟨s₀, hS hs₀⟩ * t⁻¹))
    rw [hφF, ← txExt_of_mem φ, Subgroup.coe_mul, coe_txScalar,
      (scalarGSpin_commute d.QW c _).eq] at h
    exact h

open Classical in
/-- **The sum over `Γ`-tori of `T_x` meeting `U` is the sum over elliptic maximal tori of `T_x`**
(Beuzart-Plessis, Astérisque 418, proof of Prop. 11.6.1, p. 252: the integral over `Γ(G,H)` near `x`
becomes the integral over `Γ_ani(H''_x)`).  `W'_u = W'_x` and `Z(u) ⊆ Z(x)` for `u ∈ U ∩ T_x(F)`;
`φ` is invariant under `F^×` and `T_x(F)`-conjugation and
supported in the elliptic regular elements of `U`.

* A torus `T_u ⊆ T_x`, `u ∈ U ∩ Γ(G,H)`, is the elliptic maximal torus `T_x ∩ Z(u)`, with the same
  conjugacy relation, so the classes on the left inject into those on the right.
* If `s` lies in an elliptic maximal torus `S` and `φ(s) ≠ 0`, then `s ∈ U ∩ Γ(G,H)` and `S = T_s`
  (`inf_centralizer_eq_torusOf_of_commute`).  So `φ = 0` on the tori off the image, and on the
  image the condition in the integrand can be dropped.

Non-archimedean only through the binders of earlier files; the real counterpart is the same
statement. -/
theorem tsum_txGammaClass_eq_tsum_txEllTorusClass {U : Set ↥(GSpin d.QW)}
    (hUfix : ∀ u ∈ U, u ∈ d.torusOf x → fixedSub u = fixedSub x)
    (hcent : ∀ u ∈ U, u ∈ d.torusOf x → ∀ g, Commute g u → Commute g x)
    {φ : ↥(d.torusOf x) → ℂ} (hφF : ∀ (c : Fˣ) t, φ (d.txScalar x c * t) = φ t)
    (hφc : ∀ s t, φ (s * t * s⁻¹) = φ t)
    (hφU : ∀ t, φ t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ U)
    (hφE : ∀ t, φ t ≠ 0 → t ∈ d.txEllRegSet x) :
    letI : ∀ S : Subgroup ↥(GSpin d.QW), MeasurableSpace (d.TorusQuot S) := fun _ => borel _
    haveI : ∀ S : Subgroup ↥(GSpin d.QW), BorelSpace (d.TorusQuot S) := fun _ => ⟨rfl⟩
    ∑' cl : d.TxGammaClass x U, ((d.txWeylCard x U cl : ℂ))⁻¹ *
        ∫ q : d.TorusQuot (Quot.out cl).val,
          (if ((Quotient.out q : ↥(Quot.out cl).val) : ↥(GSpin d.QW)) ∈ U ∧
              d.IsGammaElt (Quotient.out q : ↥(Quot.out cl).val) ∧
              d.torusOf (Quotient.out q : ↥(Quot.out cl).val) = (Quot.out cl).val then
            d.txExt x φ (Quotient.out q : ↥(Quot.out cl).val) else 0) ∂(probHaar _) =
      ∑' c : d.TxEllTorusClass x, ((d.txWeylCardOf x (Quot.out c).val : ℂ))⁻¹ *
        ∫ q : d.TorusQuot (Quot.out c).val,
          d.txExt x φ (Quotient.out q : ↥(Quot.out c).val) ∂(probHaar _) := by
  -- the support of `φ` on an elliptic maximal torus
  have key : ∀ (S : d.TxEllTorus x) (s : ↥(GSpin d.QW)), s ∈ S.val → d.txExt x φ s ≠ 0 →
      s ∈ U ∧ d.IsGammaElt s ∧ d.torusOf s = S.val := by
    rintro ⟨_, u₀, hu₀, rfl⟩ s hs hφs
    lift s to ↥(d.torusOf x) using hs.1
    rw [txExt_of_mem] at hφs
    have hsU := hφU s hφs
    have hfix := hUfix _ hsU s.2
    have hc := hcent _ hsU s.2
    have hΓ := (isGammaElt_iff_mem_txEllRegSet hfix hc).2 (hφE s hφs)
    exact ⟨hsU, hΓ, (inf_centralizer_eq_torusOf_of_commute hfix hc hΓ hu₀
      (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 hs.2))).symm⟩
  -- a `Γ`-torus of `T_x` meeting `U` is an elliptic maximal torus of `T_x`
  have hι : ∀ S : d.TxGammaTorus x U, ∃ t ∈ d.txEllRegSet x,
      S.val = d.torusOf x ⊓ Subgroup.centralizer {((t : ↥(d.torusOf x)) : ↥(GSpin d.QW))} := by
    rintro ⟨_, hS, u, hu, hΓ, rfl⟩
    have huT : u ∈ d.torusOf x := hS (d.self_mem_torusOf u)
    exact ⟨⟨u, huT⟩, (isGammaElt_iff_mem_txEllRegSet (u := ⟨u, huT⟩) (hUfix u hu huT)
      (hcent u hu huT)).1 hΓ, torusOf_eq_inf_centralizer (hUfix u hu huT) (hcent u hu huT)⟩
  let ι : d.TxGammaTorus x U → d.TxEllTorus x := fun S => ⟨S.val, hι S⟩
  let ι' : d.TxGammaClass x U → d.TxEllTorusClass x := Quot.map ι fun _ _ h => h
  have hι' : Function.Injective ι' := by
    rintro ⟨S₁⟩ ⟨S₂⟩ h
    exact Quot.sound ((txEllTorusConj_equivalence d x).eqvGen_iff.1 (Quot.eqvGen_exact h))
  -- the terms on the right do not depend on the representatives
  have hterm : ∀ S : d.TxEllTorus x,
      txTorusTerm φ (Quot.out (Quot.mk (d.TxEllTorusConj x) S)).val = txTorusTerm φ S.val := by
    intro S
    obtain ⟨t, ht⟩ := (txEllTorusConj_equivalence d x).eqvGen_iff.1
      (Quot.eqvGen_exact (Quot.out_eq (Quot.mk (d.TxEllTorusConj x) S)).symm)
    rw [ht, txTorusTerm_map_conj hφF hφc (le_torusOf_of_txEllTorus S)]
  have hsupp : Function.support (fun c : d.TxEllTorusClass x => txTorusTerm φ (Quot.out c).val) ⊆
      Set.range ι' := by
    intro c hc
    by_contra hcr
    refine hc (mul_eq_zero_of_right _ ((integral_congr_ae (.of_forall fun q => ?_)).trans
      (integral_zero _ _)))
    by_contra hq
    obtain ⟨hU, hΓ, hS⟩ := key (Quot.out c) _ (Quotient.out q : ↥(Quot.out c).val).2 hq
    exact hcr ⟨Quot.mk _ ⟨(Quot.out c).val, le_torusOf_of_txEllTorus _, _, hU, hΓ, hS⟩,
      Quot.out_eq c⟩
  refine Eq.trans (tsum_congr fun cl => ?_)
    (hι'.tsum_eq (f := fun c => txTorusTerm φ (Quot.out c).val) hsupp)
  have hcl : ι' cl = Quot.mk _ (ι (Quot.out cl)) := by
    conv_lhs => rw [← Quot.out_eq cl]
    rfl
  change _ = txTorusTerm φ (Quot.out (ι' cl)).val
  rw [hcl, hterm]
  refine congrArg _ (integral_congr_ae (.of_forall fun q => ?_))
  by_cases hq : d.txExt x φ (Quotient.out q : ↥(Quot.out cl).val) = 0
  · simp only [hq, ite_self]
  · exact ite_eq_left (key (ι (Quot.out cl)) _ (Quotient.out q : ↥(Quot.out cl).val).2 hq)

end GGPData

end GSpinGGP
