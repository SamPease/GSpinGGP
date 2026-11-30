/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.GermStable
import GSpinGGP.TraceFormula.NilRegGammaFinite
import GSpinGGP.TraceFormula.MGeom

/-!
# Regular germs of stable quasi-characters at `Γ(G,H)` (skeleton)
-/

open Topology Filter Module

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

open TorusTransfer HarishChandra

section Similitude

variable {F : Type*} [NontriviallyNormedField F] [PAdicField F]
variable {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]

theorem exists_similitude_isInOrbitNu {Q : QuadraticForm F W} (hQ : IsNondeg Q)
    {U : Submodule F W} (hc : IsCompl U ((bform Q).orthogonal U)) {k : ℕ}
    (hdim : finrank F U = 2 * k + 2) {ν ν' : F} (hν : ν ≠ 0) (hν' : ν' ≠ 0)
    {N N' : Module.End F W} (h : IsInOrbitNu Q U ν N) (h' : IsInOrbitNu Q U ν' N') :
    ∃ s : W ≃ₗ[F] W, (∀ u ∈ U, s u ∈ U ∧ Q (s u) = (ν' / ν) * Q u) ∧
      (∀ b ∈ (bform Q).orthogonal U, s b = b) ∧
      LinearMap.det (s : W →ₗ[F] W) = (ν' / ν) ^ (k + 1) ∧
      IsInOrbitNu Q U ν' (s.conj N) := by
  sorry

end Similitude

section Lift

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem exists_ratAt_lift_of_similitude {Q : QuadraticForm F V} (hQ : IsNondeg Q) (y : GSpin Q)
    (hy : IsSS F ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))
    (hc : IsCompl (fixedSub y) ((bform Q).orthogonal (fixedSub y))) {k : ℕ}
    (hdim : finrank F (fixedSub y) = 2 * k + 2) {lam : F} (hlam : lam ≠ 0) (s : V ≃ₗ[F] V)
    (hsU : ∀ u ∈ fixedSub y, s u ∈ fixedSub y ∧ Q (s u) = lam * Q u)
    (hsB : ∀ b ∈ (bform Q).orthogonal (fixedSub y), s b = b)
    (hdet : LinearMap.det (s : V →ₗ[F] V) = lam ^ (k + 1)) :
    ∃ g : (CliffordAlgebra (Q.baseChange (AlgebraicClosure F)))ˣ,
      g ∈ GSpin (Q.baseChange (AlgebraicClosure F)) ∧
      RatAt (QuadraticMap.IsometryEquiv.refl _) g ((y : GSpin Q) : (CliffordAlgebra Q)ˣ) ∧
      psiA (QuadraticMap.IsometryEquiv.refl _) g
          (bcHom Q (((y : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) =
        bcHom Q (((y : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∧
      ∀ Z ∈ lieCentralizer (gspin Q) (((y : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q),
        ∀ v, adV Q (transL (QuadraticMap.IsometryEquiv.refl _) g Z) v = s (adV Q Z (s.symm v)) := by
  sorry

end Lift

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F)

/-- `dim V'_x = dim W'_x + 2r + 1`. -/
theorem finrank_fixedSub_incl' (x : ↥(GSpin d.QW)) :
    finrank F (fixedSub (d.incl x)) = finrank F (fixedSub x) + (2 * d.r + 1) := by
  rw [← (d.QVfixIso x).toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun]

theorem germ_eq_germ_of_stable_diag (ψ : NontrivialAddChar F) (θ : ↥d.G → ℂ)
    (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ)
    (hstab : ∀ x ∈ regularSet d.G d.lie, ∀ x' ∈ regularSet d.G d.lie,
      d.StablyConj x x' → θ x = θ x')
    {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) :
    ∀ O ∈ NilReg (grpCentralizer d.G ((d.diag x : d.G) : d.ambientˣ))
      (lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient)),
    ∀ O' ∈ NilReg (grpCentralizer d.G ((d.diag x : d.G) : d.ambientˣ))
      (lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient)),
      germ d.G d.lie d.bilin ψ θ (d.diag x) O = germ d.G d.lie d.bilin ψ θ (d.diag x) O' := by
  intro O hO O' hO'
  have hxss := isSS_diag_of_isGammaElt d hx
  have hY : IsRegularNil _ (Quotient.out O).1 := hO
  have hY' : IsRegularNil _ (Quotient.out O').1 := hO'
  set Y := Quotient.out O
  set Y' := Quotient.out O'
  rw [← Quotient.out_eq O, ← Quotient.out_eq O']
  symm
  have hcW := d.isCompl_fixedSub_W hx
  have hcV := d.isCompl_fixedSub_V hx
  have hpar := d.finrank_fixedSub_incl' x
  obtain ⟨hY1, hY2, -, -, -, -⟩ := d.isRegularNil_diag_factors x hY
  obtain ⟨hgW, hgV⟩ := d.exists_isInOrbitNu_of_isRegularNil_diag hx hY
  obtain ⟨hgW', hgV'⟩ := d.exists_isInOrbitNu_of_isRegularNil_diag hx hY'
  -- the transported element is regular nilpotent
  have hreg : ∀ {gW : (CliffordAlgebra (d.QW.baseChange (AlgebraicClosure F)))ˣ}
      {gV : (CliffordAlgebra (d.QV.baseChange (AlgebraicClosure F)))ˣ}
      (hgW : gW ∈ GSpin (d.QW.baseChange (AlgebraicClosure F)))
      (hgV : gV ∈ GSpin (d.QV.baseChange (AlgebraicClosure F)))
      (hrW : RatAt (QuadraticMap.IsometryEquiv.refl _) gW
        ((d.fst (d.diag x) : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ))
      (hrV : RatAt (QuadraticMap.IsometryEquiv.refl _) gV
        ((d.snd (d.diag x) : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ))
      (hcW : psiA (QuadraticMap.IsometryEquiv.refl _) gW (bcHom d.QW
        (((d.fst (d.diag x) : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) =
          bcHom d.QW (((d.fst (d.diag x) : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW))
      (hcV : psiA (QuadraticMap.IsometryEquiv.refl _) gV (bcHom d.QV
        (((d.snd (d.diag x) : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) =
          bcHom d.QV (((d.snd (d.diag x) : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) :
            CliffordAlgebra d.QV)),
      IsRegularNil (lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient))
        ((transL (QuadraticMap.IsometryEquiv.refl _) gW).prodMap
          (transL (QuadraticMap.IsometryEquiv.refl _) gV) Y.1) := by
    intro gW gV hgW hgV hrW hrV hcW hcV
    let ι := prodCentralizerIso (d₁ := d) (d₂ := d)
      (φW := QuadraticMap.IsometryEquiv.refl _) (φV := QuadraticMap.IsometryEquiv.refl _)
      (x₁ := d.diag x) (y₂ := d.diag x) hgW hgV hrW hrV hcW hcV
    exact (ι.isRegularNil_iff Y.2.1).mpr hY
  by_cases hWe : Even (finrank F (fixedSub x)) ∧ 4 ≤ finrank F (fixedSub x)
  · obtain ⟨ν, hν, hN⟩ := hgW hWe.1 hWe.2
    obtain ⟨ν', hν', hN'⟩ := hgW' hWe.1 hWe.2
    obtain ⟨k, hk⟩ : ∃ k, finrank F (fixedSub x) = 2 * k + 2 := by
      obtain ⟨j, hj⟩ := hWe.1; exact ⟨j - 1, by omega⟩
    obtain ⟨s, hsU, hsB, hdet, hs⟩ := exists_similitude_isInOrbitNu d.nondeg hcW hk hν hν' hN hN'
    obtain ⟨g, hg, hr, hc, hadV⟩ := exists_ratAt_lift_of_similitude d.nondeg x hx.1 hcW hk
      (div_ne_zero hν' hν) s hsU hsB hdet
    have hr1 := ratAt_refl_one d.QV ((d.incl x : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ)
    have hc1 := psiA_refl_one d.QV (bcHom d.QV
      (((d.incl x : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV))
    refine d.germ_eq_germ_of_ratAt_conj ψ θ hθ hstab (d.diag x) hxss hg (Subgroup.one_mem _)
      hr hr1 hc hc1 Y Y' ?_
    have hR := hreg hg (Subgroup.one_mem _) hr hr1 hc hc1
    refine d.exists_conj_of_isRegularNil_diag hx hR hY' hν' one_ne_zero (fun _ _ => ⟨?_, hN'⟩)
      (fun he _ => absurd he (by rw [hpar]; exact Nat.not_even_iff_odd.mpr (hWe.1.add_odd (odd_two_mul_add_one _))))
    have he : adV d.QW ((transL (QuadraticMap.IsometryEquiv.refl _) g) Y.1.1) = s.conj
        (adV d.QW Y.1.1) := LinearMap.ext fun v => hadV _ hY1 v
    change IsInOrbitNu d.QW (fixedSub x) ν' (adV d.QW ((transL _ g) Y.1.1))
    rw [he]; exact hs
  by_cases hVe : Even (finrank F (fixedSub (d.incl x))) ∧ 4 ≤ finrank F (fixedSub (d.incl x))
  · obtain ⟨ν, hν, hN⟩ := hgV hVe.1 hVe.2
    obtain ⟨ν', hν', hN'⟩ := hgV' hVe.1 hVe.2
    obtain ⟨k, hk⟩ : ∃ k, finrank F (fixedSub (d.incl x)) = 2 * k + 2 := by
      obtain ⟨j, hj⟩ := hVe.1; exact ⟨j - 1, by omega⟩
    obtain ⟨s, hsU, hsB, hdet, hs⟩ := exists_similitude_isInOrbitNu d.nondeg_QV hcV hk hν hν' hN hN'
    obtain ⟨g, hg, hr, hc, hadV⟩ := exists_ratAt_lift_of_similitude d.nondeg_QV (d.incl x)
      (d.isSS_incl hx.1) hcV hk (div_ne_zero hν' hν) s hsU hsB hdet
    have hr1 := ratAt_refl_one d.QW ((x : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ)
    have hc1 := psiA_refl_one d.QW (bcHom d.QW
      (((x : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    refine d.germ_eq_germ_of_ratAt_conj ψ θ hθ hstab (d.diag x) hxss (Subgroup.one_mem _) hg
      hr1 hr hc1 hc Y Y' ?_
    have hR := hreg (Subgroup.one_mem _) hg hr1 hr hc1 hc
    refine d.exists_conj_of_isRegularNil_diag hx hR hY' one_ne_zero hν'
      (fun he _ => absurd hVe.1 (by rw [hpar]; exact Nat.not_even_iff_odd.mpr (he.add_odd (odd_two_mul_add_one _))))
      (fun _ _ => ⟨?_, hN'⟩)
    have he : adV d.QV ((transL (QuadraticMap.IsometryEquiv.refl _) g) Y.1.2) = s.conj
        (adV d.QV Y.1.2) := LinearMap.ext fun v => hadV _ hY2 v
    change IsInOrbitNu d.QV (fixedSub (d.incl x)) ν' (adV d.QV ((transL _ g) Y.1.2))
    rw [he]; exact hs
  -- no even factor of dimension `≥ 4`: one regular orbit
  have hr1 := ratAt_refl_one d.QW ((x : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ)
  have hc1 := psiA_refl_one d.QW (bcHom d.QW
    (((x : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
  have hr2 := ratAt_refl_one d.QV ((d.incl x : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ)
  have hc2 := psiA_refl_one d.QV (bcHom d.QV
    (((d.incl x : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV))
  refine d.germ_eq_germ_of_ratAt_conj ψ θ hθ hstab (d.diag x) hxss (Subgroup.one_mem _)
    (Subgroup.one_mem _) hr1 hr2 hc1 hc2 Y Y' ?_
  have hid : (transL (QuadraticMap.IsometryEquiv.refl (d.QW.baseChange (AlgebraicClosure F)))
      (1 : (CliffordAlgebra _)ˣ)).prodMap (transL (QuadraticMap.IsometryEquiv.refl
        (d.QV.baseChange (AlgebraicClosure F))) (1 : (CliffordAlgebra _)ˣ)) Y.1 = Y.1 :=
    Prod.ext (transL_refl_one d.QW _) (transL_refl_one d.QV _)
  rw [hid]
  exact d.exists_conj_of_isRegularNil_diag hx hY hY' one_ne_zero one_ne_zero
    (fun he h4 => absurd ⟨he, h4⟩ hWe) (fun he h4 => absurd ⟨he, h4⟩ hVe)

end GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]

/-- `bp_germ_transfer` at `Γ`-elements (skeleton). -/
theorem bp_germ_transfer_gamma (d : GGPData F) (hqs : d.IsQuasiSplit) (ψ : NontrivialAddChar F)
    (τ : InnerTwist d.QW) (θ : ↥d.G → ℂ) (θ' : ↥(d.twist τ).G → ℂ)
    (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ)
    (hθ' : IsQuasiCharacter (d.twist τ).G (d.twist τ).lie (d.twist τ).bilin ψ θ')
    (hstab : ∀ x ∈ regularSet d.G d.lie, ∀ x' ∈ regularSet d.G d.lie,
      d.StablyConj x x' → θ x = θ x')
    (hstab' : ∀ y ∈ regularSet (d.twist τ).G (d.twist τ).lie,
      ∀ y' ∈ regularSet (d.twist τ).G (d.twist τ).lie,
      (d.twist τ).StablyConj y y' → θ' y = θ' y')
    (htrans : ∀ x ∈ regularSet d.G d.lie, ∀ y ∈ regularSet (d.twist τ).G (d.twist τ).lie,
      d.StablyConjG τ x y → θ' y = θ x)
    (x : GSpin d.QW) (y : GSpin (d.twist τ).QW)
    (hx : d.IsGammaElt x) (hy : (d.twist τ).IsGammaElt y)
    (hxy : d.StronglyStablyConjW τ x y) :
    ∀ O ∈ NilReg (grpCentralizer d.G (d.diag x))
        (lieCentralizer d.lie (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient)),
    ∀ O' ∈ NilReg (grpCentralizer (d.twist τ).G ((d.twist τ).diag y))
        (lieCentralizer (d.twist τ).lie
          ((((d.twist τ).diag y : ↥(d.twist τ).G) : (d.twist τ).ambientˣ) : (d.twist τ).ambient)),
      germ (d.twist τ).G (d.twist τ).lie (d.twist τ).bilin ψ θ' ((d.twist τ).diag y) O' =
        germ d.G d.lie d.bilin ψ θ (d.diag x) O := by
  intro O hO O' hO'
  have e : germAvg d.G d.lie d.bilin ψ θ (d.diag x) = germ d.G d.lie d.bilin ψ θ (d.diag x) O :=
    germAvg_eq_germ_of_forall_eq' hO
      fun O₂ h₂ => d.germ_eq_germ_of_stable_diag ψ θ hθ hstab hx O₂ h₂ O hO
  have e' : germAvg (d.twist τ).G (d.twist τ).lie (d.twist τ).bilin ψ θ' ((d.twist τ).diag y) =
      germ (d.twist τ).G (d.twist τ).lie (d.twist τ).bilin ψ θ' ((d.twist τ).diag y) O' :=
    germAvg_eq_germ_of_forall_eq' hO'
      fun O₂ h₂ => (d.twist τ).germ_eq_germ_of_stable_diag ψ θ' hθ' hstab' hy O₂ h₂ O' hO'
  rw [← e', ← e, bp_germAvg_transfer d hqs ψ τ θ θ' hθ hθ' hstab hstab' htrans x y
    (isSS_diag_of_isGammaElt d hx) (isSS_diag_of_isGammaElt (d.twist τ) hy) hxy]

end GSpinGGP
