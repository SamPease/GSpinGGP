/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.FixTorusIntegral
import GSpinGGP.TraceFormula.DescentCovering
import GSpinGGP.TraceFormula.MGeom

/-!
# Conjugation invariance and torus-level covering for semisimple descent

Ingredients for the semisimple descent of `m_{geom,s}` (Thesis Prop 12.1.1(i); BP Astérisque 418,
§11.2, (11.2.10)–(11.2.11); Waldspurger 2010, §§7–8):

* **Conjugation invariance**: `diagConjCentralizerIso`, `orbitSpec_conj_diag`,
  `germ_orbitChoice_conj`, `gammaIntegrand_conj`, `torusIntegral_conj`, and
  `integral_torusQuot_conj_eq`.
* **Vanishing off a closed set `Ω`**: `germ_eq_zero_of_notMem_closed`,
  `gammaIntegrand_eq_zero_of_notMem`, `torusIntegral_eq_zero_of_disjoint`.
* **The descent domain and `±`-normalizer**: `descentDomain`, `pmNormalizer` (`N^±(x)`),
  `pmQuot` (`C_x = N^±(x) / Z(x)` of order `1` or `2`), stability of `T_x` and `descentDomain`
  under `N^±(x)`, and the torus-level covering conclusion
  `exists_conj_fixMap_mul_sup_of_torusIntegral_ne_zero` together with the rigidity overlap
  characterization `conj_mem_descentDomain_iff_mem_pmNormalizer`.
-/

noncomputable section

open MeasureTheory Topology Filter Module CliffordAlgebra

namespace GSpinGGP

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ## 1. Conjugation invariance of germs, `gammaIntegrand`, and `torusIntegral` -/

section ConjInvariance

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- Conjugation by `u ∈ G(F)` as an algebra automorphism of the ambient algebra `C(W) × C(V)`. -/
def ambConj (u : ↥d.G) : d.ambient ≃ₐ[F] d.ambient :=
  MulSemiringAction.toAlgEquiv F d.ambient (ConjAct.toConjAct (u : d.ambientˣ))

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

/-! ## 2. Vanishing of germs and `gammaIntegrand` off a closed set `Ω` -/

section VanishingOffClosed

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- If `Ω ⊆ G(F)` is closed and `θ` vanishes on regular elements off `Ω`, then every germ of `θ`
at a semisimple `x ∉ Ω` vanishes (`Ωᶜ` is open, so `x e^X ∈ G_reg \ Ω` for small regular `X`). -/
theorem germ_eq_zero_of_notMem_closed (ψ : NontrivialAddChar F) {Ω : Set ↥d.G} (hΩc : IsClosed Ω)
    {θ : ↥d.G → ℂ} (hθ0 : ∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0)
    {x : ↥d.G} (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) (hxΩ : x ∉ Ω)
    (O : NilOrbit (grpCentralizer d.G x) (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) :
    germ d.G d.lie d.bilin ψ θ x O = 0 := by
  by_cases hO : O ∈ NilReg (grpCentralizer d.G x)
      (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))
  · obtain ⟨ω₁, hω₁, hreg⟩ := exists_nhds_mul_expA_mem_regularSet d x hx
    have hω₂ : ∀ᶠ X in 𝓝 (0 : d.ambient), ∀ y : ↥d.G,
        ((y : d.ambientˣ) : d.ambient) = ((x : d.ambientˣ) : d.ambient) * expA F X → y ∉ Ω :=
      eventually_mem_of_isOpen_mul_expA hΩc.isOpen_compl hxΩ
    have hc : HasGermExpansion d.G d.lie d.bilin ψ θ x (fun _ => 0) := by
      refine ⟨by simp, ω₁ ∩ {X | ∀ y : ↥d.G, ((y : d.ambientˣ) : d.ambient) =
        ((x : d.ambientˣ) : d.ambient) * expA F X → y ∉ Ω},
        Filter.inter_mem hω₁ hω₂, fun X hX hXc hXr y hy => ?_⟩
      simp only [zero_mul, finsum_zero]
      exact hθ0 y (hreg X hX.1 hXc hXr y hy) (hX.2 y hy)
    exact germ_eq_of_hasGermExpansion d ψ hx hc hO
  · exact germ_of_not_mem hO

/-- If `Ω ⊆ G(F)` is closed and `θ` vanishes on regular elements off `Ω`, then
`gammaIntegrand ψ d θ T s t = 0` whenever `diag t ∉ Ω`. -/
theorem gammaIntegrand_eq_zero_of_notMem (ψ : NontrivialAddChar F) {Ω : Set ↥d.G}
    (hΩc : IsClosed Ω) {θ : ↥d.G → ℂ} (hθ0 : ∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0)
    (T : Subgroup ↥(GSpin d.QW)) (s : ℝ) {t : ↥(GSpin d.QW)} (htΩ : d.diag t ∉ Ω) :
    gammaIntegrand ψ d θ T s t = 0 := by
  unfold gammaIntegrand
  split_ifs with h
  · rw [d.germ_eq_zero_of_notMem_closed ψ hΩc hθ0 (isSS_diag_of_isSS d h.1.1) htΩ]
    simp
  · rfl

/-- If `diag(T_♮)` is disjoint from a closed `Ω` off which `θ` vanishes on `G_reg`, then
`torusIntegral ψ d θ T s = 0`. -/
theorem torusIntegral_eq_zero_of_disjoint (ψ : NontrivialAddChar F) {Ω : Set ↥d.G}
    (hΩc : IsClosed Ω) {θ : ↥d.G → ℂ} (hθ0 : ∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0)
    (T : Subgroup ↥(GSpin d.QW)) (s : ℝ)
    (hdisj : ∀ t ∈ T, d.IsGammaElt t → d.torusOf t = T → d.diag t ∉ Ω) :
    torusIntegral ψ d θ T s = 0 := by
  unfold torusIntegral
  have h0 : ∀ q : d.TorusQuot T,
      gammaIntegrand ψ d θ T s ((Quotient.out q : ↥T) : ↥(GSpin d.QW)) = 0 := fun q => by
    by_cases h : d.IsGammaElt ((Quotient.out q : ↥T) : ↥(GSpin d.QW)) ∧
        d.torusOf ((Quotient.out q : ↥T) : ↥(GSpin d.QW)) = T
    · exact d.gammaIntegrand_eq_zero_of_notMem ψ hΩc hθ0 T s
        (hdisj _ (Quotient.out q).property h.1 h.2)
    · unfold gammaIntegrand; simp only [h, ↓reduceIte]
  simp [h0]

end VanishingOffClosed

/-! ## 3. The `±`-normalizer `N^±(x)`, `C_x = N^±(x)/Z(x)`, and descent domain -/

section DescentDomainGroup

variable {F : Type} [NontriviallyNormedField F] [LocalField F] (d : GGPData F)

/-- **The `±`-normalizer `N^±(x)`** of `x ∈ GSpin(W)(F)`: the elements conjugating `x` to `±x`.
This is the group appearing in the rigidity clause of `exists_descentDomain`. -/
def pmNormalizer (x : ↥(GSpin d.QW)) : Subgroup ↥(GSpin d.QW) where
  carrier := {g | g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin d.QW (-1)}
  one_mem' := Or.inl (by simp)
  mul_mem' := by
    intro a b ha hb
    have hcomm : ∀ g : ↥(GSpin d.QW),
        g * (x * scalarGSpin d.QW (-1)) * g⁻¹ = (g * x * g⁻¹) * scalarGSpin d.QW (-1) := fun g => by
      calc g * (x * scalarGSpin d.QW (-1)) * g⁻¹
          = g * x * (scalarGSpin d.QW (-1) * g⁻¹) := by group
        _ = g * x * (g⁻¹ * scalarGSpin d.QW (-1)) := by rw [(scalarGSpin_commute d.QW (-1) g⁻¹).eq]
        _ = (g * x * g⁻¹) * scalarGSpin d.QW (-1) := by group
    have hmul : (a * b) * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ := by group
    change (a * b) * x * (a * b)⁻¹ = x ∨ (a * b) * x * (a * b)⁻¹ = x * scalarGSpin d.QW (-1)
    rw [hmul]
    rcases hb with hb | hb <;> rw [hb]
    · exact ha
    · rw [hcomm]
      rcases ha with ha | ha <;> rw [ha]
      · exact Or.inr rfl
      · left
        rw [mul_assoc, ← map_mul]
        simp
  inv_mem' := by
    intro a ha
    change a⁻¹ * x * a⁻¹⁻¹ = x ∨ a⁻¹ * x * a⁻¹⁻¹ = x * scalarGSpin d.QW (-1)
    rcases ha with ha | ha
    · left
      have := congrArg (fun z => a⁻¹ * z * a) ha
      simpa [mul_assoc] using this.symm
    · right
      have h1 := congrArg (fun z => a⁻¹ * z * a) ha
      have hcomm : a⁻¹ * (x * scalarGSpin d.QW (-1)) * a =
          (a⁻¹ * x * a) * scalarGSpin d.QW (-1) := by
        calc a⁻¹ * (x * scalarGSpin d.QW (-1)) * a
            = a⁻¹ * x * (scalarGSpin d.QW (-1) * a) := by group
          _ = a⁻¹ * x * (a * scalarGSpin d.QW (-1)) := by rw [(scalarGSpin_commute d.QW (-1) a).eq]
          _ = (a⁻¹ * x * a) * scalarGSpin d.QW (-1) := by group
      rw [hcomm] at h1
      have h2 : x = (a⁻¹ * x * a) * scalarGSpin d.QW (-1) := by
        simpa [mul_assoc] using h1
      have h3 := congrArg (· * scalarGSpin d.QW (-1)) h2
      simpa [mul_assoc, ← map_mul] using h3.symm

theorem mem_pmNormalizer_iff (x g : ↥(GSpin d.QW)) :
    g ∈ d.pmNormalizer x ↔ g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin d.QW (-1) := Iff.rfl

/-- `Z_{GSpin(W)}(x) ≤ N^±(x)`. -/
theorem centralizer_le_pmNormalizer (x : ↥(GSpin d.QW)) :
    Subgroup.centralizer {x} ≤ d.pmNormalizer x := fun g hg =>
  Or.inl (by
    have hc : g * x = x * g := Subgroup.mem_centralizer_singleton_iff.mp hg
    rw [hc, mul_inv_cancel_right])

/-- `scalarGSpin (-1) ≠ 1` in `GSpin(W)` (since `char F = 0`). -/
theorem scalarGSpin_neg_one_ne_one : scalarGSpin d.QW (-1 : Fˣ) ≠ 1 := by
  intro h
  have h1 : algebraMap F (CliffordAlgebra d.QW) (-1 : F) =
      algebraMap F (CliffordAlgebra d.QW) 1 := by
    have := congrArg (fun g : ↥(GSpin d.QW) =>
      ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) h
    simpa [scalarGSpin] using this
  have h2 : (-1 : F) = 1 := (algebraMap F (CliffordAlgebra d.QW)).injective h1
  have h3 : (2 : F) = 0 := by linear_combination -h2
  exact two_ne_zero h3

/-- The sign homomorphism `N^±(x) → ℤˣ` sending `g` to `1` if `g x g⁻¹ = x` and `-1` if
`g x g⁻¹ = -x`.  Its kernel is `Z(x)`. -/
def pmSign (x : ↥(GSpin d.QW)) : ↥(d.pmNormalizer x) →* ℤˣ := by
  classical
  refine
    { toFun := fun g => if (g : ↥(GSpin d.QW)) * x * (g : ↥(GSpin d.QW))⁻¹ = x then 1 else -1
      map_one' := by simp
      map_mul' := fun a b => ?_ }
  have hne : x * scalarGSpin d.QW (-1) ≠ x := fun h =>
    d.scalarGSpin_neg_one_ne_one (mul_left_cancel (a := x) (by simpa using h))
  have hcomm : ∀ g : ↥(GSpin d.QW),
      g * (x * scalarGSpin d.QW (-1)) * g⁻¹ = (g * x * g⁻¹) * scalarGSpin d.QW (-1) := fun g => by
    calc g * (x * scalarGSpin d.QW (-1)) * g⁻¹
        = g * x * (scalarGSpin d.QW (-1) * g⁻¹) := by group
      _ = g * x * (g⁻¹ * scalarGSpin d.QW (-1)) := by rw [(scalarGSpin_commute d.QW (-1) g⁻¹).eq]
      _ = (g * x * g⁻¹) * scalarGSpin d.QW (-1) := by group
  have hmul : ((a * b : ↥(d.pmNormalizer x)) : ↥(GSpin d.QW)) * x *
      ((a * b : ↥(d.pmNormalizer x)) : ↥(GSpin d.QW))⁻¹ =
      (a : ↥(GSpin d.QW)) * ((b : ↥(GSpin d.QW)) * x * (b : ↥(GSpin d.QW))⁻¹) *
        (a : ↥(GSpin d.QW))⁻¹ := by
    simp only [Subgroup.coe_mul, mul_inv_rev]; group
  rcases a.property with ha | ha <;> rcases b.property with hb | hb
  · rw [hmul, hb, ha]; simp
  · rw [hmul, hb, hcomm, ha]; simp [hne]
  · rw [hmul, hb, ha]; simp [hne]
  · have h1 : (a : ↥(GSpin d.QW)) * x * (a : ↥(GSpin d.QW))⁻¹ * scalarGSpin d.QW (-1) = x := by
      rw [ha, mul_assoc, ← map_mul]; simp
    rw [hmul, hb, hcomm, h1, ha]; simp [hne]

/-- `ker(pmSign x) = Z(x)` inside `N^±(x)`. -/
theorem ker_pmSign_eq (x : ↥(GSpin d.QW)) :
    (d.pmSign x).ker = (Subgroup.centralizer {x}).subgroupOf (d.pmNormalizer x) := by
  ext g
  simp only [MonoidHom.mem_ker, pmSign, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.mem_subgroupOf,
    Subgroup.mem_centralizer_singleton_iff]
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  split_ifs with h
  · refine ⟨fun _ => ?_, fun _ => rfl⟩
    calc (g : ↥(GSpin d.QW)) * x = (g : ↥(GSpin d.QW)) * x * (g : ↥(GSpin d.QW))⁻¹ *
          (g : ↥(GSpin d.QW)) := by group
      _ = x * (g : ↥(GSpin d.QW)) := by rw [h]
  · refine ⟨fun h0 => absurd h0 h1, fun hc => absurd ?_ h⟩
    rw [hc, mul_inv_cancel_right]

/-- `Z(x)` is normal in `N^±(x)`. -/
instance centralizer_subgroupOf_pmNormalizer_normal (x : ↥(GSpin d.QW)) :
    ((Subgroup.centralizer {x}).subgroupOf (d.pmNormalizer x)).Normal := by
  rw [← d.ker_pmSign_eq x]
  exact MonoidHom.normal_ker _

/-- **The sign quotient `C_x = N^±(x) / Z(x)`** (order `1` or `2`).  Its inverse cardinality
`|C_x|⁻¹` is the explicit positive constant in the semisimple descent of `m_{geom,s}`. -/
abbrev pmQuot (x : ↥(GSpin d.QW)) : Type _ :=
  ↥(d.pmNormalizer x) ⧸ ((Subgroup.centralizer {x}).subgroupOf (d.pmNormalizer x))

/-- `C_x = N^±(x) / Z(x)` injects into `ℤˣ`. -/
theorem pmQuot_injective (x : ↥(GSpin d.QW)) :
    ∃ f : d.pmQuot x →* ℤˣ, Function.Injective f := by
  refine ⟨QuotientGroup.lift _ (d.pmSign x) (fun g hg => by
    rw [← d.ker_pmSign_eq x] at hg; exact hg), ?_⟩
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  induction q using QuotientGroup.induction_on with | H g => ?_
  rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff, ← d.ker_pmSign_eq x]
  exact hq

instance finite_pmQuot (x : ↥(GSpin d.QW)) : Finite (d.pmQuot x) := by
  obtain ⟨f, hf⟩ := d.pmQuot_injective x
  exact Finite.of_injective f hf

/-- `|C_x| ∈ {1, 2}`: `|C_x| = 1` if no element of `GSpin(W)` conjugates `x` to `-x`, and `2` if
one does. -/
theorem natCard_pmQuot_le_two (x : ↥(GSpin d.QW)) : Nat.card (d.pmQuot x) ≤ 2 := by
  obtain ⟨f, hf⟩ := d.pmQuot_injective x
  have h1 := Nat.card_le_card_of_injective f hf
  have h2 : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
  omega

theorem natCard_pmQuot_pos (x : ↥(GSpin d.QW)) : 0 < Nat.card (d.pmQuot x) :=
  Nat.card_pos

theorem natCard_pmQuot_eq_one_or_two (x : ↥(GSpin d.QW)) :
    Nat.card (d.pmQuot x) = 1 ∨ Nat.card (d.pmQuot x) = 2 := by
  have h1 := d.natCard_pmQuot_pos x
  have h2 := d.natCard_pmQuot_le_two x
  omega

/-- Every `g ∈ N^±(x)` has `P(g)` commuting with `P(x)`. -/
theorem commute_specP_of_mem_pmNormalizer {x g : ↥(GSpin d.QW)} (hg : g ∈ d.pmNormalizer x) :
    Commute (specP d.QW g) (specP d.QW x) := by
  have hP : specP d.QW (g * x * g⁻¹) = specP d.QW x := by
    rcases hg with h | h <;> rw [h]
    rw [map_mul, specP_scalarGSpin_eq_one, mul_one]
  change specP d.QW g * specP d.QW x = specP d.QW x * specP d.QW g
  calc specP d.QW g * specP d.QW x
      = specP d.QW (g * x * g⁻¹) * specP d.QW g := by rw [map_mul, map_mul, map_inv]; group
    _ = specP d.QW x * specP d.QW g := by rw [hP]

/-- **`N^±(x)` normalizes `T_x`**: for `g ∈ N^±(x)` and `u ∈ T_x`, `g u g⁻¹ ∈ T_x`. -/
theorem conj_mem_torusOf_of_mem_pmNormalizer {x g u : ↥(GSpin d.QW)}
    (hg : g ∈ d.pmNormalizer x) (hu : u ∈ d.torusOf x) : g * u * g⁻¹ ∈ d.torusOf x := by
  have hcommP := d.commute_specP_of_mem_pmNormalizer hg
  refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr ?_, fun w hw => ?_⟩
  · have hux : u * x = x * u := Subgroup.mem_centralizer_singleton_iff.mp hu.1
    have hgi : g⁻¹ ∈ d.pmNormalizer x := inv_mem hg
    rcases hgi with hgi | hgi
    · have h1 : g⁻¹ * x = x * g⁻¹ := by
        calc g⁻¹ * x = g⁻¹ * x * g⁻¹⁻¹ * g⁻¹ := by group
          _ = x * g⁻¹ := by rw [hgi]
      have h2 : g * x = x * g := by
        have := congrArg (fun z => g * z * g) h1
        simpa [mul_assoc] using this.symm
      calc g * u * g⁻¹ * x = g * u * (g⁻¹ * x) := by group
        _ = g * (u * x) * g⁻¹ := by rw [h1]; group
        _ = g * (x * u) * g⁻¹ := by rw [hux]
        _ = (g * x) * u * g⁻¹ := by group
        _ = x * (g * u * g⁻¹) := by rw [h2]; group
    · have h1 : g⁻¹ * x = x * scalarGSpin d.QW (-1) * g⁻¹ := by
        calc g⁻¹ * x = g⁻¹ * x * g⁻¹⁻¹ * g⁻¹ := by group
          _ = x * scalarGSpin d.QW (-1) * g⁻¹ := by rw [hgi]
      have hgx : g * x * g⁻¹ = x * scalarGSpin d.QW (-1) := by
        rcases hg with hg' | hg'
        · exfalso
          have h0 := congrArg (fun z => g⁻¹ * z * g) hg'
          have h3 : g⁻¹ * x * g⁻¹⁻¹ = x := by
            rw [inv_inv]
            calc g⁻¹ * x * g = g⁻¹ * (g * x * g⁻¹) * g := by rw [hg']
              _ = x := by group
          rw [hgi] at h3
          exact d.scalarGSpin_neg_one_ne_one (mul_left_cancel (a := x) (by simpa using h3))
        · exact hg'
      have h2 : g * x = x * scalarGSpin d.QW (-1) * g := by
        calc g * x = (g * x * g⁻¹) * g := by group
          _ = x * scalarGSpin d.QW (-1) * g := by rw [hgx]
      have hsc_u : scalarGSpin d.QW (-1) * u = u * scalarGSpin d.QW (-1) :=
        (scalarGSpin_commute d.QW (-1) u).eq
      have hsc_g : scalarGSpin d.QW (-1) * g = g * scalarGSpin d.QW (-1) :=
        (scalarGSpin_commute d.QW (-1) g).eq
      calc g * u * g⁻¹ * x = g * u * (g⁻¹ * x) := by group
        _ = g * (u * x) * scalarGSpin d.QW (-1) * g⁻¹ := by rw [h1]; group
        _ = g * (x * u) * scalarGSpin d.QW (-1) * g⁻¹ := by rw [hux]
        _ = (g * x) * u * scalarGSpin d.QW (-1) * g⁻¹ := by group
        _ = x * scalarGSpin d.QW (-1) * g * u * scalarGSpin d.QW (-1) * g⁻¹ := by rw [h2]
        _ = x * g * u * (scalarGSpin d.QW (-1) * scalarGSpin d.QW (-1)) * g⁻¹ := by
              rw [mul_assoc x, hsc_g, ← mul_assoc x, mul_assoc (x * g), hsc_u]; group
        _ = x * (g * u * g⁻¹) := by rw [← map_mul]; simp [mul_assoc]
  · have hgw : specP d.QW g⁻¹ w ∈ fixedSub x :=
      mapsTo_fixedSub_of_commute (Commute.inv_left hcommP) w hw
    rw [specP_mul_apply, specP_mul_apply, hu.2 _ hgw, ← specP_mul_apply, mul_inv_cancel, map_one]
    rfl

variable {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- **The descent domain `μ(ω' ∩ diag') · (T_x ∩ U)`** inside `GSpin(W)(F)`: the exact set cut out
by the indicator in
`integral_torusQuot_descentDomain_gammaIntegrand_fixMap_mul_sup_eq_torusIntegral`. -/
def descentDomain (ω' : Set ↥(d.restrictFix x hx).G) (U : Set ↥(GSpin d.QW)) :
    Set ↥(GSpin d.QW) :=
  {y | ∃ (a : ↥(GSpin (d.restrictFix x hx).QW)) (b : ↥(GSpin d.QW)),
    b ∈ d.torusOf x ∧ GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * b = y ∧
    (d.restrictFix x hx).diag a ∈ ω' ∧ b ∈ U}

/-- `descentDomain` is stable under multiplication by scalars `c ∈ F^×` when `U` is. -/
theorem descentDomain_mul_scalar {ω' : Set ↥(d.restrictFix x hx).G} {U : Set ↥(GSpin d.QW)}
    (hUsc : ∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U)
    {y : ↥(GSpin d.QW)} (hy : y ∈ d.descentDomain hx ω' U) (c : Fˣ) :
    y * scalarGSpin d.QW c ∈ d.descentDomain hx ω' U := by
  obtain ⟨a, b, hbT, rfl, haω, hbU⟩ := hy
  exact ⟨a, b * scalarGSpin d.QW c, (d.torusOf x).mul_mem hbT (d.scalar_mem_torusOf x c),
    by group, haω, hUsc b hbU c⟩

theorem mul_scalar_mem_descentDomain_iff {ω' : Set ↥(d.restrictFix x hx).G} {U : Set ↥(GSpin d.QW)}
    (hUsc : ∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U)
    (y : ↥(GSpin d.QW)) (c : Fˣ) :
    y * scalarGSpin d.QW c ∈ d.descentDomain hx ω' U ↔ y ∈ d.descentDomain hx ω' U :=
  ⟨fun h => by
    have h' := d.descentDomain_mul_scalar hx hUsc h c⁻¹
    simpa [mul_assoc, ← map_mul] using h', fun h => d.descentDomain_mul_scalar hx hUsc h c⟩

/-- **`descentDomain` is open in `T`** for any subgroup `T = μ(T') ⊔ S` with `S ≤ T_x` containing
scalars (`ω'` open, `U` open in `T_x`, and `T' × S → T` is a continuous bijection modulo scalars).
In fact, more directly: `descentDomain ∩ (μ(T') ⊔ S)` is the preimage of `ω' × U` under the
factorization, and for any `T` containing scalars it is open in `T` when `T` is conjugate to
`μ(T') ⊔ S` (see `isOpen_preimage_descentDomain_sup`). -/
theorem isOpen_preimage_descentDomain_sup {ω' : Set ↥(d.restrictFix x hx).G} (hω'o : IsOpen ω')
    {U : Set ↥(GSpin d.QW)} (hUoT : IsOpen (Subtype.val ⁻¹' U : Set ↥(d.torusOf x)))
    (T' : Subgroup ↥(GSpin (d.restrictFix x hx).QW))
    {S : Subgroup ↥(GSpin d.QW)} (hS : S ≤ d.torusOf x)
    [CompactSpace ((d.restrictFix x hx).TorusQuot T')] [CompactSpace (d.TorusQuot S)]
    (hω'sc : ∀ (c : Fˣ) (g : ↥(d.restrictFix x hx).G),
      g ∈ ω' → g * (d.restrictFix x hx).diag (scalarGSpin (d.restrictFix x hx).QW c) ∈ ω')
    (hUsc : ∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U) :
    let K := T'.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S
    IsOpen {q : d.TorusQuot K |
      ((Quotient.out q : ↥K) : ↥(GSpin d.QW)) ∈ d.descentDomain hx ω' U} := by
  intro K
  set μ := GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg
  obtain ⟨e, he, -⟩ := d.exists_continuousMulEquiv_torusQuot_fixMap_sup hx T' hS
  -- Pull back along `e : (T'/A') × (S/A) ≃ₜ* K/A`.
  have hpre : e ⁻¹' {q : d.TorusQuot K |
      ((Quotient.out q : ↥K) : ↥(GSpin d.QW)) ∈ d.descentDomain hx ω' U} =
      {p : (d.restrictFix x hx).TorusQuot T' |
        (d.restrictFix x hx).diag
          ((Quotient.out p : ↥T') : ↥(GSpin (d.restrictFix x hx).QW)) ∈ ω'} ×ˢ
      {r : d.TorusQuot S | ((Quotient.out r : ↥S) : ↥(GSpin d.QW)) ∈ U} := by
    ext ⟨p, r⟩
    simp only [Set.mem_preimage, Set.mem_prod]
    set a := (Quotient.out p : ↥T')
    set b := (Quotient.out r : ↥S)
    have hepr : e (p, r) =
        ((⟨μ a * b, Subgroup.mul_mem_sup ⟨a, a.property, rfl⟩ b.property⟩ : ↥K) :
          d.TorusQuot K) := by
      conv_lhs => rw [← QuotientGroup.out_eq' p, ← QuotientGroup.out_eq' r]
      exact he a b
    obtain ⟨c, hc⟩ : ∃ c : Fˣ,
        ((Quotient.out (e (p, r)) : ↥K) : ↥(GSpin d.QW)) = μ a * b * scalarGSpin d.QW c := by
      have h := QuotientGroup.leftRel_apply.mp
        (Quotient.exact (hepr.symm.trans (QuotientGroup.out_eq' (e (p, r))).symm))
      obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp h
      refine ⟨c, ?_⟩
      have h1 := congrArg Subtype.val
        (mul_inv_cancel_left (⟨μ a * b, Subgroup.mul_mem_sup ⟨a, a.property, rfl⟩ b.property⟩ : ↥K)
          (Quotient.out (e (p, r))))
      rw [Subgroup.coe_mul, ← hc] at h1
      exact h1.symm
    change ((Quotient.out (e (p, r)) : ↥K) : ↥(GSpin d.QW)) ∈ d.descentDomain hx ω' U ↔
      (d.restrictFix x hx).diag (a : ↥(GSpin (d.restrictFix x hx).QW)) ∈ ω' ∧
      (b : ↥(GSpin d.QW)) ∈ U
    rw [hc, d.mul_scalar_mem_descentDomain_iff hx hUsc]
    constructor
    · rintro ⟨a₁, b₁, hb₁T, hab, ha₁ω, hb₁U⟩
      have hmem : μ (a₁⁻¹ * a) ∈ d.torusOf x := by
        have : μ (a₁⁻¹ * a) = b₁ * (b : ↥(GSpin d.QW))⁻¹ := by
          rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, hab, mul_inv_cancel_right]
        rw [this]
        exact (d.torusOf x).mul_mem hb₁T ((d.torusOf x).inv_mem (hS b.property))
      obtain ⟨c', hc'⟩ := d.exists_eq_scalarGSpin_of_fixMap_mem_torusOf hx _ hmem
      have haeq : (a : ↥(GSpin (d.restrictFix x hx).QW)) =
          a₁ * scalarGSpin (d.restrictFix x hx).QW c' := by
        rw [← hc', mul_inv_cancel_left]
      have hbeq : (b : ↥(GSpin d.QW)) = b₁ * scalarGSpin d.QW c'⁻¹ := by
        have h1 : μ a = μ a₁ * scalarGSpin d.QW c' := by rw [haeq, map_mul, map_scalarGSpin]
        rw [h1, mul_assoc] at hab
        have h2 : b₁ = scalarGSpin d.QW c' * b := mul_left_cancel hab
        rw [h2, (scalarGSpin_commute d.QW c' b).eq, mul_assoc, ← map_mul, mul_inv_cancel,
          map_one, mul_one]
      refine ⟨?_, ?_⟩
      · rw [haeq, map_mul]; exact hω'sc c' _ ha₁ω
      · rw [hbeq]; exact hUsc b₁ hb₁U c'⁻¹
    · rintro ⟨haω, hbU⟩
      exact ⟨a, b, hS b.property, rfl, haω, hbU⟩
  rw [← e.toHomeomorph.isOpen_preimage]
  change IsOpen (e ⁻¹' _)
  rw [hpre]
  refine IsOpen.prod ?_ ?_
  · rw [← (QuotientGroup.isQuotientMap_mk _).isOpen_preimage]
    have h1 : (QuotientGroup.mk : ↥T' → (d.restrictFix x hx).TorusQuot T') ⁻¹'
        {p | (d.restrictFix x hx).diag
          ((Quotient.out p : ↥T') : ↥(GSpin (d.restrictFix x hx).QW)) ∈ ω'} =
        (fun a : ↥T' =>
          (d.restrictFix x hx).diag (a : ↥(GSpin (d.restrictFix x hx).QW))) ⁻¹' ω' := by
      ext a
      simp only [Set.mem_preimage]
      change (d.restrictFix x hx).diag ((Quotient.out (a : (d.restrictFix x hx).TorusQuot T') :
        ↥T') : ↥(GSpin (d.restrictFix x hx).QW)) ∈ ω' ↔ _
      obtain ⟨c, hc⟩ : ∃ c : Fˣ, ((Quotient.out (a : (d.restrictFix x hx).TorusQuot T') : ↥T') :
          ↥(GSpin (d.restrictFix x hx).QW)) = (a : ↥(GSpin (d.restrictFix x hx).QW)) *
          scalarGSpin (d.restrictFix x hx).QW c := by
        have h := QuotientGroup.leftRel_apply.mp
          (Quotient.exact (QuotientGroup.out_eq' (a : (d.restrictFix x hx).TorusQuot T')).symm)
        obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp h
        refine ⟨c, ?_⟩
        have h1 := congrArg Subtype.val
          (mul_inv_cancel_left a (Quotient.out (a : (d.restrictFix x hx).TorusQuot T')))
        rw [Subgroup.coe_mul, ← hc] at h1
        exact h1.symm
      rw [hc, map_mul]
      refine ⟨fun h => ?_, fun h => hω'sc c _ h⟩
      have h' := hω'sc c⁻¹ _ h
      rw [mul_assoc, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, mul_one] at h'
      exact h'
    rw [h1]
    exact hω'o.preimage ((GSpinGGP.continuous_diag (d.restrictFix x hx)).comp continuous_subtypeVal)
  · rw [← (QuotientGroup.isQuotientMap_mk _).isOpen_preimage]
    have h2 : (QuotientGroup.mk : ↥S → d.TorusQuot S) ⁻¹'
        {r | ((Quotient.out r : ↥S) : ↥(GSpin d.QW)) ∈ U} =
        (Subgroup.inclusion hS) ⁻¹' (Subtype.val ⁻¹' U) := by
      ext b
      simp only [Set.mem_preimage, Subgroup.coe_inclusion]
      change ((Quotient.out (b : d.TorusQuot S) : ↥S) : ↥(GSpin d.QW)) ∈ U ↔ _
      obtain ⟨c, hc⟩ : ∃ c : Fˣ, ((Quotient.out (b : d.TorusQuot S) : ↥S) : ↥(GSpin d.QW)) =
          (b : ↥(GSpin d.QW)) * scalarGSpin d.QW c := by
        have h := QuotientGroup.leftRel_apply.mp
          (Quotient.exact (QuotientGroup.out_eq' (b : d.TorusQuot S)).symm)
        obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp h
        refine ⟨c, ?_⟩
        have h1 := congrArg Subtype.val (mul_inv_cancel_left b (Quotient.out (b : d.TorusQuot S)))
        rw [Subgroup.coe_mul, ← hc] at h1
        exact h1.symm
      rw [hc]
      refine ⟨fun h => ?_, fun h => hUsc _ h c⟩
      have h' := hUsc _ h c⁻¹
      simpa [mul_assoc, ← map_mul] using h'
    rw [h2]
    exact hUoT.preimage (continuous_subtypeVal.subtype_mk _)

/-- **`N^±(x)` stabilizes `descentDomain`** under twist stability of `ω'` and `N^±(x)`-invariance
of `U`. -/
theorem conj_mem_descentDomain_of_mem_pmNormalizer
    {ω' : Set ↥(d.restrictFix x hx).G} {U : Set ↥(GSpin d.QW)}
    (hUpm : ∀ g : ↥(GSpin d.QW), g ∈ d.pmNormalizer x → ∀ u ∈ U, g * u * g⁻¹ ∈ U)
    (htw : ∀ g : ↥(GSpin d.QW), g ∈ d.pmNormalizer x →
      ∀ y'₁ y'₂ : ↥(GSpin (d.restrictFix x hx).QW),
        g * GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₁ * g⁻¹ =
          GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₂ →
        (d.restrictFix x hx).diag y'₁ ∈ ω' → (d.restrictFix x hx).diag y'₂ ∈ ω')
    {g : ↥(GSpin d.QW)} (hg : g ∈ d.pmNormalizer x)
    {y : ↥(GSpin d.QW)} (hy : y ∈ d.descentDomain hx ω' U) :
    g * y * g⁻¹ ∈ d.descentDomain hx ω' U := by
  obtain ⟨a, b, hbT, rfl, haω, hbU⟩ := hy
  have hcommP := d.commute_specP_of_mem_pmNormalizer hg
  have hpres : ∀ w, ∃ w', specP d.QW g (d.fixIsoW x w) = d.fixIsoW x w' := fun w =>
    let ⟨w', hw'⟩ := d.fixIsoW_surj x (mapsTo_fixedSub_of_commute hcommP _ (d.fixIsoW_mem x w))
    ⟨w', hw'.symm⟩
  obtain ⟨a₂, ha₂⟩ := GSpin.exists_conj_map_eq d.nondeg (d.fixIsoW x) (d.restrictFix x hx).nondeg
    hpres a
  refine ⟨a₂, g * b * g⁻¹, d.conj_mem_torusOf_of_mem_pmNormalizer hg hbT, ?_,
    htw g hg a a₂ ha₂ haω, hUpm g hg b hbU⟩
  rw [← ha₂]
  group

theorem conj_mem_descentDomain_iff_of_mem_pmNormalizer
    {ω' : Set ↥(d.restrictFix x hx).G} {U : Set ↥(GSpin d.QW)}
    (hUpm : ∀ g : ↥(GSpin d.QW), g ∈ d.pmNormalizer x → ∀ u ∈ U, g * u * g⁻¹ ∈ U)
    (htw : ∀ g : ↥(GSpin d.QW), g ∈ d.pmNormalizer x →
      ∀ y'₁ y'₂ : ↥(GSpin (d.restrictFix x hx).QW),
        g * GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₁ * g⁻¹ =
          GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₂ →
        (d.restrictFix x hx).diag y'₁ ∈ ω' → (d.restrictFix x hx).diag y'₂ ∈ ω')
    {g : ↥(GSpin d.QW)} (hg : g ∈ d.pmNormalizer x) (y : ↥(GSpin d.QW)) :
    g * y * g⁻¹ ∈ d.descentDomain hx ω' U ↔ y ∈ d.descentDomain hx ω' U :=
  ⟨fun h => by
    have h' := d.conj_mem_descentDomain_of_mem_pmNormalizer hx hUpm htw (inv_mem hg) h
    simpa [mul_assoc] using h',
   fun h => d.conj_mem_descentDomain_of_mem_pmNormalizer hx hUpm htw hg h⟩

/-- **Rigidity characterization of overlaps**: for any `y ∈ descentDomain` and `g ∈ GSpin(W)`,
`g y g⁻¹ ∈ descentDomain ↔ g ∈ N^±(x)` (combining the rigidity clause and `N^±(x)`-invariance). -/
theorem conj_mem_descentDomain_iff_mem_pmNormalizer
    {ω' : Set ↥(d.restrictFix x hx).G} {U : Set ↥(GSpin d.QW)}
    (hUpm : ∀ g : ↥(GSpin d.QW), g ∈ d.pmNormalizer x → ∀ u ∈ U, g * u * g⁻¹ ∈ U)
    (htw : ∀ g : ↥(GSpin d.QW), g ∈ d.pmNormalizer x →
      ∀ y'₁ y'₂ : ↥(GSpin (d.restrictFix x hx).QW),
        g * GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₁ * g⁻¹ =
          GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₂ →
        (d.restrictFix x hx).diag y'₁ ∈ ω' → (d.restrictFix x hx).diag y'₂ ∈ ω')
    (hrig : ∀ (y'₁ y'₂ : ↥(GSpin (d.restrictFix x hx).QW)) (u₁ u₂ : ↥(GSpin d.QW)),
      u₁ ∈ U → u₁ ∈ d.torusOf x → (d.restrictFix x hx).diag y'₁ ∈ ω' →
      u₂ ∈ U → u₂ ∈ d.torusOf x → (d.restrictFix x hx).diag y'₂ ∈ ω' →
      ∀ (g : ↥(GSpin d.QW)) (c : Fˣ),
        g * (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₁ * u₁) * g⁻¹ =
          GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₂ * u₂ * scalarGSpin d.QW c →
        g ∈ d.pmNormalizer x)
    {y : ↥(GSpin d.QW)} (hy : y ∈ d.descentDomain hx ω' U) (g : ↥(GSpin d.QW)) :
    g * y * g⁻¹ ∈ d.descentDomain hx ω' U ↔ g ∈ d.pmNormalizer x := by
  constructor
  · intro hgy
    obtain ⟨a₁, b₁, hb₁T, rfl, ha₁ω, hb₁U⟩ := hy
    obtain ⟨a₂, b₂, hb₂T, he₂, ha₂ω, hb₂U⟩ := hgy
    exact hrig a₁ a₂ b₁ b₂ hb₁U hb₁T ha₁ω hb₂U hb₂T ha₂ω g 1 (by simpa using he₂.symm)
  · intro hg
    exact d.conj_mem_descentDomain_of_mem_pmNormalizer hx hUpm htw hg hy

/-- **Covering absorbs the scalar into `U ∩ T_x`**: every `t` with `diag t ∈ Ω` has a conjugate
in `descentDomain`. -/
theorem exists_conj_mem_descentDomain_of_mem_Ω
    {ω' : Set ↥(d.restrictFix x hx).G} {U : Set ↥(GSpin d.QW)} {Ω : Set ↥d.G}
    (hUsc : ∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U)
    (hcov : ∀ t : ↥(GSpin d.QW), d.diag t ∈ Ω →
      ∃ (g : ↥(GSpin d.QW)) (c : Fˣ) (y' : ↥(GSpin (d.restrictFix x hx).QW))
        (u : ↥(GSpin d.QW)), u ∈ U ∧ u ∈ d.torusOf x ∧ (d.restrictFix x hx).diag y' ∈ ω' ∧
        g * t * g⁻¹ = GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u *
          scalarGSpin d.QW c)
    {t : ↥(GSpin d.QW)} (ht : d.diag t ∈ Ω) :
    ∃ g : ↥(GSpin d.QW), g * t * g⁻¹ ∈ d.descentDomain hx ω' U := by
  obtain ⟨g, c, y', u, huU, huT, hy'ω, hgt⟩ := hcov t ht
  exact ⟨g, y', u * scalarGSpin d.QW c, (d.torusOf x).mul_mem huT (d.scalar_mem_torusOf x c),
    by rw [← mul_assoc, ← hgt], hy'ω, hUsc u huU c⟩

end DescentDomainGroup

/-! ## 4. Torus-level conclusion: nonzero `torusIntegral` implies conjugate to `μ(T') ⊔ S` -/

section TorusCoveringConclusion

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- **Conjugation step (torus level)** (Thesis Prop 12.1.1(i); BP Astérisque 418, §11.2):
if `θ` vanishes on regular elements off a closed set `Ω` covered by `descentDomain`, and
`torusIntegral ψ d θ T s ≠ 0`, then `T` is `GSpin(W)(F)`-conjugate to `μ(T') ⊔ S` where
`T' = torusOf y'` for `y' ∈ Γ(G'_x, H'_x)` and `S = torusOf u ≤ T_x` for `u ∈ U ∩ T_x ∩ Γ(G,H)`. -/
theorem exists_conj_fixMap_mul_sup_of_torusIntegral_ne_zero (ψ : NontrivialAddChar F)
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    {ω' : Set ↥(d.restrictFix x hx).G} {U : Set ↥(GSpin d.QW)} {Ω : Set ↥d.G}
    (hΩc : IsClosed Ω)
    (hUsc : ∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U)
    (hUfix : ∀ u ∈ U, u ∈ d.torusOf x → fixedSub u = fixedSub x)
    (hcov : ∀ t : ↥(GSpin d.QW), d.diag t ∈ Ω →
      ∃ (g : ↥(GSpin d.QW)) (c : Fˣ) (y' : ↥(GSpin (d.restrictFix x hx).QW))
        (u : ↥(GSpin d.QW)), u ∈ U ∧ u ∈ d.torusOf x ∧ (d.restrictFix x hx).diag y' ∈ ω' ∧
        g * t * g⁻¹ = GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u *
          scalarGSpin d.QW c)
    (hcent : ∀ (y' : ↥(GSpin (d.restrictFix x hx).QW)) (u : ↥(GSpin d.QW)),
      u ∈ U → u ∈ d.torusOf x → (d.restrictFix x hx).diag y' ∈ ω' →
      ∀ g : ↥d.G,
        g * d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) =
          d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) * g →
        g * d.diag x = d.diag x * g)
    {θ : ↥d.G → ℂ} (hθ0 : ∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0)
    {T : Subgroup ↥(GSpin d.QW)} {s : ℝ} (hne : torusIntegral ψ d θ T s ≠ 0) :
    ∃ (g : ↥(GSpin d.QW)) (y' : ↥(GSpin (d.restrictFix x hx).QW)) (u : ↥(GSpin d.QW)),
      (d.restrictFix x hx).IsGammaElt y' ∧ u ∈ U ∧ u ∈ d.torusOf x ∧ d.IsGammaElt u ∧
      d.torusOf u ≤ d.torusOf x ∧
      T.map (MulAut.conj g).toMonoidHom =
        ((d.restrictFix x hx).torusOf y').map
          (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ d.torusOf u := by
  by_contra hnone
  apply hne
  refine d.torusIntegral_eq_zero_of_disjoint ψ hΩc hθ0 T s fun t _ htΓ htT htΩ => hnone ?_
  obtain ⟨g, y', u, huT, hyu, hy'ω, huU⟩ :=
    d.exists_conj_mem_descentDomain_of_mem_Ω hx hUsc hcov htΩ
  set μ := GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg
  have hgtΓ : d.IsGammaElt (μ y' * u) := hyu ▸ d.isGammaElt_conj htΓ g
  have hfu : fixedSub u = fixedSub x := hUfix u huU huT
  have hcentW : ∀ h : ↥(GSpin d.QW), h * (μ y' * u) = (μ y' * u) * h → h * x = x * h := by
    intro h hh
    have hG := hcent y' u huU huT hy'ω (d.diag h) (by
      rw [← map_mul, ← map_mul, hh])
    have := congrArg d.fst hG
    simpa [map_mul, fst_diag] using this
  have huΓ : d.IsGammaElt u :=
    d.isGammaElt_of_isGammaElt_fixMap_mul hx hxss y' huT hfu hcentW hgtΓ
  have hy'Γ : (d.restrictFix x hx).IsGammaElt y' :=
    (d.isGammaElt_fixMap_mul_iff hx hxss y' huT hfu huΓ hcentW).mp hgtΓ
  have hTu : d.torusOf u ≤ d.torusOf x := by
    intro z hz
    have hxu : x ∈ d.torusOf u := ⟨Subgroup.mem_centralizer_singleton_iff.mpr
      (Subgroup.mem_centralizer_singleton_iff.mp huT.1).symm, fun v hv => by
        rw [hfu] at hv; exact (_root_.GSpinGGP.mem_fixedSub_iff x v).mp hv⟩
    refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr (huΓ.2.1 z hz x hxu).symm.eq.symm, ?_⟩
    rw [← hfu]; exact hz.2
  have hTeq : T.map (MulAut.conj g).toMonoidHom =
      ((d.restrictFix x hx).torusOf y').map μ ⊔ d.torusOf u := by
    rw [← htT, ← d.torusOf_conj, ← hyu]
    exact d.torusOf_fixMap_mul_gen hx hxss y' huT hfu huΓ.1 huΓ.2.1 hcentW
  exact ⟨g, y', u, hy'Γ, huU, huT, huΓ, hTu, hTeq⟩

end TorusCoveringConclusion

end GGPData

end GSpinGGP
