/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.ExpSubOneDet

/-!
# `D^G(e^Z) = D^G(Z)` near `0`

For a Lie subalgebra `𝔤` of a finite-dimensional algebra `A` over an ultrametric local field and
`Z ∈ 𝔤` near `0`, the Weyl discriminant of `e^Z` on `𝔤` equals that of `Z`
(`eventually_weylDisc_eq_weylDiscLie`, Thesis §2.1): on `𝔤`, `Ad(e^Z) = e^{ad Z}`
(`expA_ad_eq`, compressed to `𝔤` by `eventually_map_expA_of_pow`), and the trailing coefficients of
the characteristic polynomials of `1 − e^B` and `B` agree in absolute value for `B` near `0`
(`eventually_absF_trailingCoeff_charpoly_one_sub_expA`).
-/

noncomputable section

open Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type*} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
  {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [TopologicalSpace A]
  [IsModuleTopology F A]

/-- **`D^G(e^Z) = D^G(Z)` for `Z ∈ 𝔤` near `0`** (`weylDisc`, `weylDiscLie`; Thesis §2.1). -/
theorem eventually_weylDisc_eq_weylDiscLie (𝔤 : LieSubalgebra F A) :
    ∀ᶠ Z in 𝓝 (0 : A), Z ∈ 𝔤 → ∀ x : Aˣ, (x : A) = expA F Z →
      weylDisc 𝔤 x = weylDiscLie 𝔤 Z := by
  classical
  let E := ↥𝔤.toSubmodule
  let _ : TopologicalSpace (Module.End F A) := moduleTopology F (Module.End F A)
  have : IsModuleTopology F (Module.End F A) := ⟨rfl⟩
  let _ : TopologicalSpace (Module.End F E) := moduleTopology F (Module.End F E)
  have : IsModuleTopology F (Module.End F E) := ⟨rfl⟩
  let _ := isTopologicalRing_of_moduleTopology F (Module.End F A)
  let _ := isTopologicalRing_of_moduleTopology F (Module.End F E)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl 𝔤.toSubmodule
  let π : A →ₗ[F] E := Submodule.projectionOnto _ C hC
  let ρ : Module.End F A →ₗ[F] Module.End F E :=
    { toFun := fun T => π ∘ₗ T ∘ₗ 𝔤.toSubmodule.subtype
      map_add' := fun S T => by ext; simp
      map_smul' := fun c T => by ext; simp }
  have hρ : ∀ (T : Module.End F A) (h : ∀ v ∈ 𝔤.toSubmodule, T v ∈ 𝔤.toSubmodule),
      ρ T = T.restrict h := by
    intro T h
    refine LinearMap.ext fun w => ?_
    change π (T w) = _
    exact Submodule.projectionOnto_apply_left hC ⟨T w, h w w.2⟩
  have hpowρ : ∀ (T : Module.End F A), (∀ v ∈ 𝔤.toSubmodule, T v ∈ 𝔤.toSubmodule) →
      ∀ n : ℕ, ρ (T ^ n) = ρ T ^ n := by
    intro T h n
    have hn : ∀ v ∈ 𝔤.toSubmodule, (T ^ n) v ∈ 𝔤.toSubmodule := by
      intro v hv
      induction n with
      | zero => simpa using hv
      | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact h _ ih
    rw [hρ _ hn, hρ _ h, Module.End.pow_restrict]
  set ad : A →ₗ[F] Module.End F A := (Algebra.lmul F A).toLinearMap - mulRightₗ with had
  have hadZ : ∀ Z, ad Z = LinearMap.mulLeft F Z - LinearMap.mulRight F Z := fun Z => rfl
  have hadc : Continuous ad := IsModuleTopology.continuous_of_linearMap ad
  have hρadc : Continuous (ρ ∘ₗ ad) := IsModuleTopology.continuous_of_linearMap _
  have h1 := (hadc.tendsto' 0 0 (map_zero ad)).eventually (eventually_map_expA_of_pow (F := F) ρ)
  have h2 := expA_ad_eq F (B := A)
  obtain ⟨U₃, hU₃, hneg⟩ := expA_mul_expA_neg F (A := A)
  obtain ⟨U₄, hU₄, hstab⟩ := exists_nhds_expA_conj_mem F (A := A)
  have h5 := (hρadc.tendsto' 0 0 (map_zero _)).eventually
    (eventually_absF_trailingCoeff_charpoly_one_sub_expA (F := F) (V := E))
  filter_upwards [h1, h2, hU₃, hU₄, h5] with Z hZ1 hZ2 hZ3 hZ4 hZ5 hZ x hx
  have hL : ∀ Y ∈ 𝔤.toSubmodule, ad Z Y ∈ 𝔤.toSubmodule := by
    intro Y hY
    have := 𝔤.lie_mem hZ hY
    rwa [Ring.lie_def] at this
  have hxinv : (((x⁻¹ : Aˣ)) : A) = expA F (-Z) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hx]; exact hneg Z hZ3)
  have hconj : ∀ X, conjAd F x X = expA F Z * X * expA F (-Z) := fun X => by
    change (x : A) * X * ((x⁻¹ : Aˣ) : A) = _
    rw [hx, hxinv]
  have hX : ∀ X ∈ 𝔤.toSubmodule, conjAd F x X ∈ 𝔤.toSubmodule := by
    intro X hX
    rw [hconj]
    exact hstab Z hZ4 𝔤.toSubmodule (fun r hr => hL r hr) X hX
  have hX' : ∀ X ∈ 𝔤.toSubmodule,
      (conjAd F x).toLinearEquiv.toLinearMap X ∈ 𝔤.toSubmodule := hX
  have hL' : ∀ Y ∈ 𝔤.toSubmodule,
      (LinearMap.mulLeft F Z - LinearMap.mulRight F Z) Y ∈ 𝔤.toSubmodule := hL
  -- `Ad x = e^{ad Z}` on `A`, hence on `𝔤`
  have hAd : (conjAd F x).toLinearEquiv.toLinearMap = expA F (ad Z) := by
    rw [hadZ, hZ2]
    refine LinearMap.ext fun X => ?_
    change conjAd F x X = expA F Z * (X * expA F (-Z))
    rw [hconj, mul_assoc]
  have hres : (conjAd F x).toLinearEquiv.toLinearMap.restrict hX' = expA F (ρ (ad Z)) := by
    rw [← hρ _ hX', hAd]
    exact hZ1 (hpowρ _ hL)
  unfold weylDisc weylDiscLie
  rw [dite_eq_left hX, dite_eq_left hL', hres, ← hρ _ hL']
  exact hZ5

omit [IsUltrametricDist F] [TopologicalSpace A] [IsModuleTopology F A] in
/-- **A central complement does not change `D^G`**: if `𝔤 = 𝔷 ⊕ 𝔥` with `𝔷` central in `A` and
`𝔥 ⊆ 𝔤` a Lie subalgebra, then `D^𝔤(X) = D^𝔥(X)` for `X ∈ 𝔥` (`ad X` vanishes on `𝔷`, which only
contributes a power of the variable to the characteristic polynomial). -/
theorem weylDiscLie_eq_of_isCompl_of_central {𝔤 𝔥 : LieSubalgebra F A} {𝔷 : Submodule F A}
    (h𝔥 : 𝔥 ≤ 𝔤) (h𝔷 : 𝔷 ≤ 𝔤.toSubmodule) (hsup : 𝔷 ⊔ 𝔥.toSubmodule = 𝔤.toSubmodule)
    (hdisj : Disjoint 𝔷 𝔥.toSubmodule) (hcent : ∀ z ∈ 𝔷, ∀ y : A, z * y = y * z)
    {X : A} (hX : X ∈ 𝔥) : weylDiscLie 𝔤 X = weylDiscLie 𝔥 X := by
  classical
  set f : Module.End F A := LinearMap.mulLeft F X - LinearMap.mulRight F X with hfdef
  have hmem : ∀ (𝔨 : LieSubalgebra F A), X ∈ 𝔨 → ∀ Y ∈ 𝔨.toSubmodule, f Y ∈ 𝔨.toSubmodule := by
    intro 𝔨 hX𝔨 Y hY
    have := 𝔨.lie_mem hX𝔨 hY
    rwa [Ring.lie_def] at this
  have hL𝔤 := hmem 𝔤 (h𝔥 hX)
  have hL𝔥 := hmem 𝔥 hX
  unfold weylDiscLie
  rw [dite_eq_left hL𝔤, dite_eq_left hL𝔥]
  congr 1
  set g := f.restrict hL𝔤
  set P := 𝔷.comap 𝔤.toSubmodule.subtype
  set R := 𝔥.toSubmodule.comap 𝔤.toSubmodule.subtype
  have hPR : IsCompl P R := by
    constructor
    · rw [Submodule.disjoint_def]
      intro w hwP hwR
      exact Subtype.ext (Submodule.disjoint_def.mp hdisj _ hwP hwR)
    · rw [codisjoint_iff, eq_top_iff]
      rintro w -
      have hw : (w : A) ∈ 𝔷 ⊔ 𝔥.toSubmodule := by rw [hsup]; exact w.2
      obtain ⟨z, hz, y, hy, hzy⟩ := Submodule.mem_sup.mp hw
      have hw' : w = ⟨z, h𝔷 hz⟩ + ⟨y, h𝔥 hy⟩ := Subtype.ext (by simpa using hzy.symm)
      rw [hw']
      exact Submodule.add_mem_sup (show _ ∈ P from hz) (show _ ∈ R from hy)
  have hgz : ∀ w ∈ P, g w = 0 := by
    intro w hw
    refine Subtype.ext ?_
    change X * (w : A) - (w : A) * X = 0
    have hc := hcent _ hw X
    simp only [Submodule.subtype_apply] at hc
    rw [hc, sub_self]
  have hP : ∀ w ∈ P, g w ∈ P := fun w hw => by rw [hgz w hw]; exact P.zero_mem
  have hR : ∀ w ∈ R, g w ∈ R := fun w hw => hL𝔥 _ hw
  have hg0 : g.restrict hP = 0 := by
    refine LinearMap.ext fun w => Subtype.ext ?_
    change g (w : ↥𝔤.toSubmodule) = 0
    exact hgz w w.2
  rw [charpoly_eq_mul_of_isCompl hPR hP hR, Polynomial.trailingCoeff_mul, hg0,
    trailingCoeff_charpoly_zero, one_mul]
  let e : R ≃ₗ[F] ↥𝔥.toSubmodule := Submodule.comapSubtypeEquivOfLe h𝔥
  rw [← e.charpoly_conj]
  congr 2
end GSpinGGP
