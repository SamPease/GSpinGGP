/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.MGeom
import GSpinGGP.TraceFormula.OrbitChoiceDescent
import GSpinGGP.GGP.GermTransfer

/-!
# Conjugation invariance of germs, `gammaIntegrand`, and `torusIntegral`

Conjugation invariance of `OrbitSpec`, `orbitChoice`, germs at `orbitChoice`, `gammaIntegrand`,
change of variables on `T/A`, and `torusIntegral` under `GSpin(W)(F)`-conjugation (Thesis
Prop. 12.1.1(i), (12.1.7); BP Astérisque 418, §11.2, (11.2.11); Waldspurger 2010, §8.3,
Lemme 8.3).

* `ambConj`, `diagConjCentralizerIso`: ambient conjugation by `d.diag g` as a `CentralizerIso`.
* `fixedSub_conj_eq_map`, `prod_top_fixedSub_conj_eq_map`, `orbitSpec_conj_diag`,
  `nilOrbitEquiv_diagConj_orbitChoice`: transport of `OrbitSpec` and `orbitChoice`.
* `germ_orbitChoice_conj`, `gammaIntegrand_conj`, `integral_torusQuot_conj_eq`,
  `torusIntegral_conj`: conjugation invariance of germs, `gammaIntegrand`, torus-quotient
  integrals, and `torusIntegral`.
-/

noncomputable section

open MeasureTheory Topology Filter Module CliffordAlgebra

namespace GSpinGGP

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ## Conjugation invariance of germs, `gammaIntegrand`, and `torusIntegral` -/

section ConjInvariance

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- Conjugation by `u ∈ G(F)` as an algebra automorphism of the ambient algebra `C(W) × C(V)`:
`unitConj` at the unit underlying `u`. -/
abbrev ambConj (u : ↥d.G) : d.ambient ≃ₐ[F] d.ambient :=
  unitConj F (u : d.ambientˣ)

theorem ambConj_apply (u : ↥d.G) (a : d.ambient) :
    d.ambConj u a = ((u : d.ambientˣ) : d.ambient) * a * ((((u : d.ambientˣ)⁻¹ : d.ambientˣ) :
      d.ambient)) := rfl

theorem ambConj_inv_apply (u : ↥d.G) (a : d.ambient) :
    d.ambConj u⁻¹ a = ((((u : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient)) * a *
      ((u : d.ambientˣ) : d.ambient) := by
  simp [ambConj_apply]

theorem ambConj_ambConj_inv (u : ↥d.G) (a : d.ambient) :
    d.ambConj u (d.ambConj u⁻¹ a) = a := by
  simp [ambConj_apply, mul_assoc]

theorem ambConj_inv_ambConj (u : ↥d.G) (a : d.ambient) :
    d.ambConj u⁻¹ (d.ambConj u a) = a := by
  simp [ambConj_apply, mul_assoc]

/-- **Conjugation by `d.diag g` is a `CentralizerIso`** between the descent data at `d.diag t`
and at `d.diag (g * t * g⁻¹)`. -/
def diagConjCentralizerIso (g t : ↥(GSpin d.QW)) :
    CentralizerIso d.G d.lie d.bilin d.G d.lie d.bilin
      ((d.diag t : ↥d.G) : d.ambientˣ)
      ((d.diag (g * t * g⁻¹) : ↥d.G) : d.ambientˣ) := by
  let u : ↥d.G := d.diag g
  have hdt : ((d.diag (g * t * g⁻¹) : ↥d.G) : d.ambientˣ) =
      (u : d.ambientˣ) * ((d.diag t : ↥d.G) : d.ambientˣ) * (u : d.ambientˣ)⁻¹ := by
    simp [u, map_mul, map_inv]
  have hdtA : (((d.diag (g * t * g⁻¹) : ↥d.G) : d.ambientˣ) : d.ambient) =
      d.ambConj u (((d.diag t : ↥d.G) : d.ambientˣ) : d.ambient) := by
    rw [hdt]; rfl
  exact CentralizerIso.ofSubalgebra ⊤ ⊤ (d.ambConj u).toLinearMap (d.ambConj u⁻¹).toLinearMap
    (fun _ _ => trivial) (fun _ _ => trivial) (map_one (d.ambConj u))
    (fun a _ b _ => map_mul (d.ambConj u) a b)
    (fun a _ => d.ambConj_inv_ambConj u a) (fun a _ => d.ambConj_ambConj_inv u a)
    (fun _ _ => trivial) (fun _ _ => trivial)
    (fun Y hY => by
      obtain ⟨hY𝔤, hXY⟩ := mem_lieCentralizer.mp hY
      refine mem_lieCentralizer.mpr ⟨d.conj_mem_lie_of_mem (u : d.ambientˣ) u.property Y hY𝔤, ?_⟩
      rw [hdtA]
      change d.ambConj u _ * d.ambConj u Y = d.ambConj u Y * d.ambConj u _
      rw [← map_mul, ← map_mul, hXY])
    (fun Y hY => by
      obtain ⟨hY𝔤, hXY⟩ := mem_lieCentralizer.mp hY
      refine mem_lieCentralizer.mpr ⟨?_, ?_⟩
      · have h := d.conj_mem_lie_of_mem (u⁻¹ : d.ambientˣ) u⁻¹.property Y hY𝔤
        simpa [ambConj_apply] using h
      · rw [hdtA] at hXY
        have h := congrArg (d.ambConj u⁻¹) hXY
        simp only [map_mul, ambConj_inv_ambConj] at h
        exact h)
    (fun _ _ => trivial) (fun _ _ => trivial)
    (fun v hv w hw => by
      have hw' : w = (u : d.ambientˣ) * v * (u : d.ambientˣ)⁻¹ := Units.ext (by rw [hw]; rfl)
      subst hw'
      refine ⟨d.G.mul_mem (d.G.mul_mem u.property hv.1) (inv_mem u.property), ?_⟩
      change _ ∈ Subgroup.centralizer {((d.diag (g * t * g⁻¹) : ↥d.G) : d.ambientˣ)}
      rw [Subgroup.mem_centralizer_singleton_iff, hdt]
      have hc := Subgroup.mem_centralizer_singleton_iff.mp hv.2
      calc ((u : d.ambientˣ) * v * (u : d.ambientˣ)⁻¹) *
            ((u : d.ambientˣ) * ((d.diag t : ↥d.G) : d.ambientˣ) * (u : d.ambientˣ)⁻¹)
          = (u : d.ambientˣ) * (v * ((d.diag t : ↥d.G) : d.ambientˣ)) * (u : d.ambientˣ)⁻¹ := by
              group
        _ = (u : d.ambientˣ) * (((d.diag t : ↥d.G) : d.ambientˣ) * v) * (u : d.ambientˣ)⁻¹ := by
              rw [hc]
        _ = ((u : d.ambientˣ) * ((d.diag t : ↥d.G) : d.ambientˣ) * (u : d.ambientˣ)⁻¹) *
            ((u : d.ambientˣ) * v * (u : d.ambientˣ)⁻¹) := by group)
    (fun v hv w hw => by
      have hw' : w = (u : d.ambientˣ)⁻¹ * v * (u : d.ambientˣ) := Units.ext (by
        rw [hw]; exact d.ambConj_inv_apply u v)
      subst hw'
      refine ⟨d.G.mul_mem (d.G.mul_mem (inv_mem u.property) hv.1) u.property, ?_⟩
      change _ ∈ Subgroup.centralizer {((d.diag t : ↥d.G) : d.ambientˣ)}
      rw [Subgroup.mem_centralizer_singleton_iff]
      have hc := Subgroup.mem_centralizer_singleton_iff.mp hv.2
      rw [hdt] at hc
      have hc' := congrArg (fun z : d.ambientˣ => (u : d.ambientˣ)⁻¹ * z * (u : d.ambientˣ)) hc
      change Commute _ _
      rw [Commute, SemiconjBy]
      simpa [mul_assoc] using hc')
    (fun Y _ Z _ => by
      have h := d.bilin_conj u Y Z
      simpa [ambConj_apply] using h)

theorem diagConjCentralizerIso_lin (g t : ↥(GSpin d.QW)) (X : d.ambient) :
    (d.diagConjCentralizerIso g t).lin X = d.ambConj (d.diag g) X := rfl

/-- `W'_{g t g⁻¹} = P(g)(W'_t)`. -/
theorem fixedSub_conj_eq_map (g t : ↥(GSpin d.QW)) :
    fixedSub (g * t * g⁻¹) = (fixedSub t).map (specPIso g).toIsometry.toLinearMap := by
  ext v
  simp only [fixedSub, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
    Submodule.mem_map]
  constructor
  · intro hv
    refine ⟨specP d.QW g⁻¹ v, ?_, ?_⟩
    · change specP d.QW t (specP d.QW g⁻¹ v) = specP d.QW g⁻¹ v
      apply (specP d.QW g).injective
      change specP d.QW g (specP d.QW t (specP d.QW g⁻¹ v)) = specP d.QW g (specP d.QW g⁻¹ v)
      rw [← specP_mul_apply, ← specP_mul_apply, ← specP_mul_apply, mul_inv_cancel, map_one]
      exact hv
    · change specP d.QW g (specP d.QW g⁻¹ v) = v
      rw [← specP_mul_apply, mul_inv_cancel, map_one]; rfl
  · rintro ⟨w, hw, rfl⟩
    change specP d.QW (g * t * g⁻¹) (specP d.QW g w) = specP d.QW g w
    rw [← specP_mul_apply, mul_assoc, inv_mul_cancel, mul_one, specP_mul_apply,
      show specP d.QW t w = w from hw]

/-- `V'_{g t g⁻¹} = P(incl g)(V'_t)` (as `(W'_{g t g⁻¹}) × Z`). -/
theorem prod_top_fixedSub_conj_eq_map (g t : ↥(GSpin d.QW)) :
    (fixedSub (g * t * g⁻¹)).prod (⊤ : Submodule F d.Z) =
      ((fixedSub t).prod (⊤ : Submodule F d.Z)).map
        (specPIso (d.incl g)).toIsometry.toLinearMap := by
  rw [prod_top_eq_fixedSub_incl, prod_top_eq_fixedSub_incl, map_mul, map_mul, map_inv]
  ext v
  simp only [fixedSub, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
    Submodule.mem_map]
  constructor
  · intro hv
    refine ⟨specP d.QV (d.incl g)⁻¹ v, ?_, ?_⟩
    · change specP d.QV (d.incl t) (specP d.QV (d.incl g)⁻¹ v) = specP d.QV (d.incl g)⁻¹ v
      apply (specP d.QV (d.incl g)).injective
      change specP d.QV (d.incl g) (specP d.QV (d.incl t) (specP d.QV (d.incl g)⁻¹ v)) =
        specP d.QV (d.incl g) (specP d.QV (d.incl g)⁻¹ v)
      rw [← specP_mul_apply, ← specP_mul_apply, ← specP_mul_apply, mul_inv_cancel, map_one]
      exact hv
    · change specP d.QV (d.incl g) (specP d.QV (d.incl g)⁻¹ v) = v
      rw [← specP_mul_apply, mul_inv_cancel, map_one]; rfl
  · rintro ⟨w, hw, rfl⟩
    change specP d.QV (d.incl g * d.incl t * (d.incl g)⁻¹) (specP d.QV (d.incl g) w) =
      specP d.QV (d.incl g) w
    rw [← specP_mul_apply, mul_assoc, inv_mul_cancel, mul_one, specP_mul_apply,
      show specP d.QV (d.incl t) w = w from hw]

/-- **Luo's recipe `OrbitSpec` is invariant under diagonal conjugation**:
`OrbitSpec d (g t g⁻¹) (diag(g) Z diag(g)⁻¹) ↔ OrbitSpec d t Z` for `Z ∈ 𝔤`. -/
theorem orbitSpec_conj_diag (g t : ↥(GSpin d.QW)) {Z : d.ambient} (hZ : Z ∈ d.lie) :
    OrbitSpec d (g * t * g⁻¹) (d.ambConj (d.diag g) Z) ↔ OrbitSpec d t Z := by
  have hW := d.fixedSub_conj_eq_map g t
  have hV := d.prod_top_fixedSub_conj_eq_map g t
  have fW : finrank F ↥(fixedSub (g * t * g⁻¹)) = finrank F ↥(fixedSub t) := by
    rw [hW]
    exact (Submodule.equivMapOfInjective _ (specPIso g).toLinearEquiv.injective _).finrank_eq.symm
  have fV : finrank F ↥((fixedSub (g * t * g⁻¹)).prod (⊤ : Submodule F d.Z)) =
      finrank F ↥((fixedSub t).prod (⊤ : Submodule F d.Z)) := by
    rw [hV]
    exact (Submodule.equivMapOfInjective _
      (specPIso (d.incl g)).toLinearEquiv.injective _).finrank_eq.symm
  have hval : d.ambConj (d.diag g) Z =
      ((((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Z.1 *
          (((g : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)),
        (((d.incl g : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) * Z.2 *
          (((d.incl g : (CliffordAlgebra d.QV)ˣ)⁻¹ : (CliffordAlgebra d.QV)ˣ) :
            CliffordAlgebra d.QV))) := rfl
  unfold OrbitSpec
  rw [fW, fV, hval]
  split_ifs
  · rw [hV]
    exact SingleBlock.isInOrbitNu_map_iff (specPIso (d.incl g)).toIsometry
      (specPIso (d.incl g)).toLinearEquiv.injective fun v _ => by
        change specP d.QV (d.incl g) (adV d.QV Z.2 v) =
          adV d.QV _ (specP d.QV (d.incl g) v)
        rw [adV_conj (d.incl g) hZ.2, ← specP_mul_apply, inv_mul_cancel, map_one]; rfl
  · rw [hW]
    exact SingleBlock.isInOrbitNu_map_iff (specPIso g).toIsometry
      (specPIso g).toLinearEquiv.injective fun v _ => by
        change specP d.QW g (adV d.QW Z.1 v) = adV d.QW _ (specP d.QW g v)
        rw [adV_conj g hZ.1, ← specP_mul_apply, inv_mul_cancel, map_one]; rfl
  · exact Iff.rfl

/-- Helper for `nilOrbitEquiv_diagConj_orbitChoice`, kept abstract in `ι` so `ofSubalgebra` is
never unfolded during typechecking. -/
private theorem nilOrbitEquiv_diagConj_orbitChoice_aux (g : ↥(GSpin d.QW)) {t : ↥(GSpin d.QW)}
    (ht : d.IsGammaElt t)
    (ι : CentralizerIso d.G d.lie d.bilin d.G d.lie d.bilin
      ((d.diag t : ↥d.G) : d.ambientˣ) ((d.diag (g * t * g⁻¹) : ↥d.G) : d.ambientˣ))
    (hlin : ∀ X, ι.lin X = d.ambConj (d.diag g) X) :
    ι.nilOrbitEquiv d.conj_mem_lie_of_mem (orbitChoice d t) = orbitChoice d (g * t * g⁻¹) := by
  set E := ι.nilOrbitEquiv d.conj_mem_lie_of_mem
  have ht' : d.IsGammaElt (g * t * g⁻¹) := d.isGammaElt_conj ht g
  have hreg : ∀ O, E O ∈ NilReg _ _ ↔ O ∈ NilReg _ _ :=
    ι.nilOrbitEquiv_mem_nilReg_iff d.conj_mem_lie_of_mem d.conj_mem_lie_of_mem
  have hspec : ∀ O, (∃ X ∈ nilOrbitSet (E O), OrbitSpec d (g * t * g⁻¹) (X : d.ambient)) ↔
      ∃ X ∈ nilOrbitSet O, OrbitSpec d t (X : d.ambient) := by
    intro O
    induction O using Quotient.inductionOn with | h Y => ?_
    constructor
    · rintro ⟨X, ⟨hXn, hXO⟩, hXs⟩
      have hEO : E (Quotient.mk _ Y) = Quotient.mk _ (ι.nilMap Y) := rfl
      rw [hEO] at hXO
      obtain ⟨h', hh', hh'e⟩ := Quotient.exact hXO
      obtain ⟨h, hh, rfl⟩ := ι.grp_surjOn hh'
      have hZmem : (((h⁻¹ : d.ambientˣ) : d.ambient) * Y.val * ((h : d.ambientˣ) : d.ambient)) ∈
          lieCentralizer d.lie (((d.diag t : ↥d.G) : d.ambientˣ) : d.ambient) := by
        simpa using conj_mem_lieCentralizer d.conj_mem_lie_of_mem (inv_mem hh) Y.property.1
      have hX' : (X : d.ambient) = d.ambConj (d.diag g)
          (((h⁻¹ : d.ambientˣ) : d.ambient) * Y.val * ((h : d.ambientˣ) : d.ambient)) := by
        have hc := ι.map_conj h hh (((h⁻¹ : d.ambientˣ) : d.ambient) * Y.val * ((h : d.ambientˣ) :
          d.ambient)) hZmem
        have heq : (h : d.ambient) * (((h⁻¹ : d.ambientˣ) : d.ambient) * Y.val *
            ((h : d.ambientˣ) : d.ambient)) * (↑h⁻¹ : d.ambient) = Y.val := by
          simp [mul_assoc]
        rw [heq] at hc
        change _ = (ι.grp h : d.ambient) * _ * (↑(ι.grp h)⁻¹ : d.ambient) at hc
        have hYeq : (ι.grp h : d.ambient) * (X : d.ambient) * (↑(ι.grp h)⁻¹ : d.ambient) =
            ι.lin Y.val := hh'e
        rw [← hYeq] at hc
        have h1 := congrArg (fun a : d.ambient =>
          ((ι.grp h)⁻¹ : d.ambientˣ).val * a * (ι.grp h : d.ambientˣ).val) hc
        simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] at h1
        rw [hlin] at h1
        simpa [mul_assoc] using h1
      refine ⟨⟨_, hZmem⟩, ⟨?_, ?_⟩, ?_⟩
      · obtain ⟨k, hk⟩ := Y.property.2
        refine ⟨k, ?_⟩
        have hpow : ∀ n,
            (((h⁻¹ : d.ambientˣ) : d.ambient) * Y.val * ((h : d.ambientˣ) : d.ambient)) ^ n =
            ((h⁻¹ : d.ambientˣ) : d.ambient) * Y.val ^ n * ((h : d.ambientˣ) : d.ambient) := by
          intro n; induction n with
          | zero => simp
          | succ n ih => rw [pow_succ, pow_succ, ih]; simp [mul_assoc]
        change (((h⁻¹ : d.ambientˣ) : d.ambient) * Y.val * ((h : d.ambientˣ) : d.ambient)) ^ k = 0
        rw [hpow, hk, mul_zero, zero_mul]
      · exact Quotient.sound ⟨h, hh, by simp [mul_assoc]⟩
      · rw [hX'] at hXs
        exact (d.orbitSpec_conj_diag g t (mem_lieCentralizer.mp hZmem).1).mp hXs
    · rintro ⟨X, ⟨hXn, hXO⟩, hXs⟩
      refine ⟨⟨ι.lin X.val, ι.bijOn.mapsTo X.property⟩,
        ⟨(ι.isNilpotent_iff X.val X.property).mpr hXn, ?_⟩, ?_⟩
      · rw [← hXO]; rfl
      · change OrbitSpec d (g * t * g⁻¹) (ι.lin X.val)
        rw [hlin]
        exact (d.orbitSpec_conj_diag g t (mem_lieCentralizer.mp X.property).1).mpr hXs
  by_cases hex : ∃ O ∈ NilReg (grpCentralizer d.G ((d.diag t : ↥d.G) : d.ambientˣ))
      (lieCentralizer d.lie (((d.diag t : ↥d.G) : d.ambientˣ) : d.ambient)),
      ∃ X ∈ nilOrbitSet O, OrbitSpec d t (X : d.ambient)
  · obtain ⟨O, hO, hOX⟩ := hex
    have hEO : E O ∈ NilReg (grpCentralizer d.G ((d.diag (g * t * g⁻¹) : ↥d.G) : d.ambientˣ))
        (lieCentralizer d.lie (((d.diag (g * t * g⁻¹) : ↥d.G) : d.ambientˣ) : d.ambient)) :=
      (hreg O).mpr hO
    have hEOX : ∃ X ∈ nilOrbitSet (E O), OrbitSpec d (g * t * g⁻¹) (X : d.ambient) :=
      (hspec O).mpr hOX
    have e1 : orbitChoice d t = O := d.orbitChoice_eq_of_orbitSpec ht hO hOX
    have e2 : orbitChoice d (g * t * g⁻¹) = E O := d.orbitChoice_eq_of_orbitSpec ht' hEO hEOX
    rw [e1, e2]
  · have hex' : ¬ ∃ O' ∈ NilReg (grpCentralizer d.G ((d.diag (g * t * g⁻¹) : ↥d.G) : d.ambientˣ))
        (lieCentralizer d.lie (((d.diag (g * t * g⁻¹) : ↥d.G) : d.ambientˣ) : d.ambient)),
        ∃ X ∈ nilOrbitSet O', OrbitSpec d (g * t * g⁻¹) (X : d.ambient) := by
      rintro ⟨O', hO', hO'X⟩
      have h1 : E (E.symm O') = O' := Equiv.apply_symm_apply E O'
      refine hex ⟨E.symm O', (hreg (E.symm O')).mp (h1.symm ▸ hO'),
        (hspec (E.symm O')).mp (h1.symm ▸ hO'X)⟩
    have e1 := d.orbitChoice_eq_of_not_exists t hex
    have e2 := d.orbitChoice_eq_of_not_exists (g * t * g⁻¹) hex'
    rw [e1, e2]
    change Quotient.mk _ (ι.nilMap ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩) = _
    refine congrArg (Quotient.mk _) (Subtype.ext ?_)
    exact map_zero ι.lin

/-- **`orbitChoice` is transported by conjugation**: `Ad(diag g)` sends `orbitChoice d t` to
`orbitChoice d (g t g⁻¹)` for `t ∈ Γ(G,H)`. -/
theorem nilOrbitEquiv_diagConj_orbitChoice (g : ↥(GSpin d.QW)) {t : ↥(GSpin d.QW)}
    (ht : d.IsGammaElt t) :
    (d.diagConjCentralizerIso g t).nilOrbitEquiv d.conj_mem_lie_of_mem (orbitChoice d t) =
      orbitChoice d (g * t * g⁻¹) :=
  d.nilOrbitEquiv_diagConj_orbitChoice_aux g ht (d.diagConjCentralizerIso g t)
    (d.diagConjCentralizerIso_lin g t)

/-- **Germs at `orbitChoice` are conjugation invariant**: for a quasi-character `θ` and
`t ∈ Γ(G,H)`, `c_{θ, O_{gtg⁻¹}}(diag(gtg⁻¹)) = c_{θ, O_t}(diag t)`. -/
theorem germ_orbitChoice_conj (ψ : NontrivialAddChar F) {θ : ↥d.G → ℂ}
    (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ) (g : ↥(GSpin d.QW)) {t : ↥(GSpin d.QW)}
    (ht : d.IsGammaElt t) :
    germ d.G d.lie d.bilin ψ θ (d.diag (g * t * g⁻¹)) (orbitChoice d (g * t * g⁻¹)) =
      germ d.G d.lie d.bilin ψ θ (d.diag t) (orbitChoice d t) := by
  have ht' : d.IsGammaElt (g * t * g⁻¹) := d.isGammaElt_conj ht g
  have hss : IsSS F (((d.diag t : ↥d.G) : d.ambientˣ) : d.ambient) := isSS_diag_of_isSS d ht.1
  have hss' : IsSS F (((d.diag (g * t * g⁻¹) : ↥d.G) : d.ambientˣ) : d.ambient) :=
    isSS_diag_of_isSS d ht'.1
  rw [← d.nilOrbitEquiv_diagConj_orbitChoice g ht]
  refine germ_eq_germ_of_centralizerIso d d ψ θ θ hθ (d.diag t) (d.diag (g * t * g⁻¹)) hss hss'
    (d.diagConjCentralizerIso g t) ?_ (orbitChoice d t)
  obtain ⟨ω, hω, hreg⟩ := exists_nhds_mul_expA_mem_regularSet d (d.diag t) hss
  set u : ↥d.G := d.diag g
  have hexp : ∀ X : d.ambient, d.ambConj u (expA F X) = expA F (d.ambConj u X) := fun X =>
    map_expA_of_leftInverse (d.ambConj u).toLinearMap (d.ambConj u⁻¹).toLinearMap
      (fun n => map_pow (d.ambConj u) X n) (fun n => d.ambConj_inv_ambConj u (X ^ n))
  refine ⟨ω, hω, fun X hXω hX hXr y' hy' => ?_⟩
  set z : ↥d.G := u⁻¹ * y' * u
  have hz : ((z : d.ambientˣ) : d.ambient) =
      (((d.diag t : ↥d.G) : d.ambientˣ) : d.ambient) * expA F X := by
    have hdt : (((d.diag (g * t * g⁻¹) : ↥d.G) : d.ambientˣ) : d.ambient) =
        d.ambConj u (((d.diag t : ↥d.G) : d.ambientˣ) : d.ambient) := by
      simp [u, ambConj_apply, map_mul, map_inv]
    have hy'' : ((y' : d.ambientˣ) : d.ambient) =
        d.ambConj u ((((d.diag t : ↥d.G) : d.ambientˣ) : d.ambient) * expA F X) := by
      rw [hy', hdt, diagConjCentralizerIso_lin, ← hexp, map_mul]
    have h1 : ((z : d.ambientˣ) : d.ambient) = d.ambConj u⁻¹ ((y' : d.ambientˣ) : d.ambient) := by
      simp [z, ambConj_inv_apply]
    rw [h1, hy'', ambConj_inv_ambConj]
  refine ⟨z, hz, ?_⟩
  have hyz : y' = u * z * u⁻¹ := by simp [z, mul_assoc]
  rw [hyz]
  exact hθ.1 u z (hreg X hXω hX hXr z hz)

/-- **`gammaIntegrand` is conjugation invariant** for any quasi-character `θ`. -/
theorem gammaIntegrand_conj (ψ : NontrivialAddChar F) {θ : ↥d.G → ℂ}
    (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ) (T : Subgroup ↥(GSpin d.QW)) (s : ℝ)
    (g t : ↥(GSpin d.QW)) :
    gammaIntegrand ψ d θ (T.map (MulAut.conj g).toMonoidHom) s (g * t * g⁻¹) =
      gammaIntegrand ψ d θ T s t := by
  have hΓ : d.IsGammaElt (g * t * g⁻¹) ↔ d.IsGammaElt t :=
    ⟨fun h => by
      have h' := d.isGammaElt_conj h g⁻¹
      simpa [mul_assoc] using h', fun h => d.isGammaElt_conj h g⟩
  have hT : d.torusOf (g * t * g⁻¹) = T.map (MulAut.conj g).toMonoidHom ↔ d.torusOf t = T := by
    rw [d.torusOf_conj]
    constructor
    · intro h
      have h' := congrArg (Subgroup.map (MulAut.conj g⁻¹).toMonoidHom) h
      simp only [Subgroup.map_map] at h'
      have e : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom = MonoidHom.id _ := by
        apply MonoidHom.ext; intro a
        change g⁻¹ * (g * a * g⁻¹) * g⁻¹⁻¹ = a; group
      rwa [e, Subgroup.map_id, Subgroup.map_id] at h'
    · intro h; rw [h]
  unfold gammaIntegrand
  by_cases h : d.IsGammaElt t ∧ d.torusOf t = T
  · have h' : d.IsGammaElt (g * t * g⁻¹) ∧ d.torusOf (g * t * g⁻¹) =
        T.map (MulAut.conj g).toMonoidHom := ⟨hΓ.mpr h.1, hT.mpr h.2⟩
    simp only [h', h]
    rw [d.germ_orbitChoice_conj ψ hθ g h.1, deltaGGP_conj]
    have hw : weylDisc d.lie ((d.diag (g * t * g⁻¹) : ↥d.G) : d.ambientˣ) =
        weylDisc d.lie ((d.diag t : ↥d.G) : d.ambientˣ) := by
      have e : d.diag (g * t * g⁻¹) = d.diag g * d.diag t * (d.diag g)⁻¹ := by
        simp [map_mul, map_inv]
      rw [e]
      exact d.weylDisc_conj (d.diag g)
    rw [hw]
  · have h' : ¬ (d.IsGammaElt (g * t * g⁻¹) ∧ d.torusOf (g * t * g⁻¹) =
        T.map (MulAut.conj g).toMonoidHom) := fun hh => h ⟨hΓ.mp hh.1, hT.mp hh.2⟩
    simp only [h', h, ↓reduceIte]

/-- **Change of variables on `T/A` by conjugation** for any `F^×`-invariant function `f` on `gTg⁻¹`.
Holds unconditionally (when `T/A` is noncompact both measures are `0`). -/
theorem integral_torusQuot_conj_eq (T : Subgroup ↥(GSpin d.QW)) (g : ↥(GSpin d.QW))
    (f : ↥(GSpin d.QW) → ℂ)
    (hf : ∀ t ∈ T.map (MulAut.conj g).toMonoidHom, ∀ c : Fˣ, f (t * scalarGSpin d.QW c) = f t) :
    letI : MeasurableSpace (d.TorusQuot (T.map (MulAut.conj g).toMonoidHom)) := borel _
    letI : MeasurableSpace (d.TorusQuot T) := borel _
    haveI : BorelSpace (d.TorusQuot (T.map (MulAut.conj g).toMonoidHom)) := ⟨rfl⟩
    haveI : BorelSpace (d.TorusQuot T) := ⟨rfl⟩
    ∫ q : d.TorusQuot (T.map (MulAut.conj g).toMonoidHom),
        f ((Quotient.out q : ↥(T.map (MulAut.conj g).toMonoidHom)) : ↥(GSpin d.QW))
        ∂(probHaar (d.TorusQuot (T.map (MulAut.conj g).toMonoidHom))) =
      ∫ q : d.TorusQuot T, f (g * ((Quotient.out q : ↥T) : ↥(GSpin d.QW)) * g⁻¹)
        ∂(probHaar (d.TorusQuot T)) := by
  let _ : MeasurableSpace (d.TorusQuot (T.map (MulAut.conj g).toMonoidHom)) := borel _
  have _ : BorelSpace (d.TorusQuot (T.map (MulAut.conj g).toMonoidHom)) := ⟨rfl⟩
  let _ : MeasurableSpace (d.TorusQuot T) := borel _
  have _ : BorelSpace (d.TorusQuot T) := ⟨rfl⟩
  let E := d.torusQuotConj T g
  by_cases hC : CompactSpace (d.TorusQuot T)
  · have : CompactSpace (d.TorusQuot T) := hC
    have : CompactSpace (d.TorusQuot (T.map (MulAut.conj g).toMonoidHom)) :=
      E.toHomeomorph.compactSpace
    rw [← map_probHaar E]
    refine (E.toHomeomorph.measurableEmbedding.integral_map _).trans
      (integral_congr_ae (Filter.Eventually.of_forall fun q => ?_))
    have hq : ((d.torusConjHomeomorph T g (Quotient.out q) :
        ↥(T.map (MulAut.conj g).toMonoidHom)) :
        d.TorusQuot (T.map (MulAut.conj g).toMonoidHom)) = E q := by
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      rfl
    obtain ⟨a, ha, hout⟩ : ∃ a ∈ d.scalarsIn (T.map (MulAut.conj g).toMonoidHom),
        Quotient.out (E q) = d.torusConjHomeomorph T g (Quotient.out q) * a := by
      have h := QuotientGroup.leftRel_apply.mp
        (Quotient.exact (hq.trans (QuotientGroup.out_eq' _).symm))
      exact ⟨_, h, by group⟩
    obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp ha
    have hval : ((Quotient.out (E q) : ↥(T.map (MulAut.conj g).toMonoidHom)) : ↥(GSpin d.QW)) =
        (g * ((Quotient.out q : ↥T) : ↥(GSpin d.QW)) * g⁻¹) * scalarGSpin d.QW c := by
      rw [hout, Subgroup.coe_mul, d.coe_torusConjHomeomorph, ← hc]
    change f ((Quotient.out (E q) : ↥(T.map (MulAut.conj g).toMonoidHom)) : ↥(GSpin d.QW)) = _
    rw [hval]
    exact hf _ (d.torusConjHomeomorph T g (Quotient.out q)).property c
  · have hC' : ¬ CompactSpace (d.TorusQuot (T.map (MulAut.conj g).toMonoidHom)) := fun h =>
      hC (E.symm.toHomeomorph.compactSpace)
    simp only [probHaar, hC, hC', ↓reduceDIte, integral_zero_measure]

/-- **`torusIntegral` is conjugation invariant** (`T ↦ g T g⁻¹`) for every `θ ∈ QC d χ`. -/
theorem torusIntegral_conj (ψ : NontrivialAddChar F) {χ : CentralCharOn d} {θ : ↥d.G → ℂ}
    (hθ : θ ∈ QC d χ) (T : Subgroup ↥(GSpin d.QW)) (g : ↥(GSpin d.QW)) (s : ℝ) :
    torusIntegral ψ d θ (T.map (MulAut.conj g).toMonoidHom) s = torusIntegral ψ d θ T s := by
  unfold torusIntegral
  rw [d.integral_torusQuot_conj_eq T g
    (fun t => gammaIntegrand ψ d θ (T.map (MulAut.conj g).toMonoidHom) s t)
    (fun t _ c => by
      rw [← (scalarGSpin_commute d.QW c t).eq]
      exact gammaIntegrand_scalar_mul_of_mem_QC ψ d hθ _ s c t)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  exact d.gammaIntegrand_conj ψ (hθ.1 ψ) T s g _

end ConjInvariance

end GGPData

end GSpinGGP
