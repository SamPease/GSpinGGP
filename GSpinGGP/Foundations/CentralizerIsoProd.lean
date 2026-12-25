/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CentralizerIso
import GSpinGGP.Foundations.ExpLocal
import TauCeti.LinearAlgebra.End.Prod

/-!
# Non-unital embeddings of descent data and abelian nilpotent orbits

General tools for embedding a factor `(H, 𝔫, b)` into an ambient algebra along an injective
non-unital algebra homomorphism `e : A →ₙₐ[F] A'` (such as `X ↦ (X, 0)` or `Y ↦ (0, j Y)` in a
product algebra `A₁ × A₂`), together with bilinear sums on products and nilpotent orbits on abelian
Lie subalgebras:

* `prodBilin`, `prodBilin_apply`: orthogonal sum `b₁ ⊕ b₂` on `A₁ × A₂`;
* `nonUnitalToLieHom`: a non-unital algebra map as a Lie-algebra homomorphism;
* `unitalExt`, `unitsExt`, `unitsExt_algHom`, `unitsExt_conj`: the unital extension
  `(a, c) ↦ e a + c (1 - e 1)` on `A × F` and the induced unit map `g ↦ e g + (1 - e 1)`;
* `isSS_map_nonUnital_iff`, `isNilpotent_map_nonUnital_iff`, `isRegularSS_map_nonUnital_iff`,
  `eventually_expA_nonUnital`, `CentralizerIso.ofNonUnital`: semisimplicity, nilpotency,
  regularity, exponential compatibility, and descent-data isomorphism along `e`;
* `eq_zero_of_isNilpotent_of_isLieAbelian`, `subsingleton_nilOrbit_of_isLieAbelian`,
  `isRegularSS_zero_of_isLieAbelian`: on an abelian Lie subalgebra with a nondegenerate bilinear
  form killing commuting nilpotents, `0` is the unique nilpotent element (so `NilOrbit` is a
  subsingleton) and `0` is regular semisimple.
-/

noncomputable section

open Filter Topology

attribute [local instance 2000] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-! ## 1. Product bilinear forms and non-unital embeddings -/

section NonUnitalAlg

variable {F : Type*} [Field F] {A A' A₁ A₂ : Type*}
  [Ring A] [Algebra F A] [Ring A'] [Algebra F A']
  [Ring A₁] [Algebra F A₁] [Ring A₂] [Algebra F A₂]

/-- The orthogonal sum `b₁ ⊕ b₂` of bilinear forms on `A₁ × A₂`:
`(p, q) ↦ b₁ p.1 q.1 + b₂ p.2 q.2`. -/
def prodBilin (b₁ : LinearMap.BilinForm F A₁) (b₂ : LinearMap.BilinForm F A₂) :
    LinearMap.BilinForm F (A₁ × A₂) :=
  b₁.compl₁₂ (LinearMap.fst F A₁ A₂) (LinearMap.fst F A₁ A₂) +
    b₂.compl₁₂ (LinearMap.snd F A₁ A₂) (LinearMap.snd F A₁ A₂)

@[simp] theorem prodBilin_apply (b₁ : LinearMap.BilinForm F A₁) (b₂ : LinearMap.BilinForm F A₂)
    (p q : A₁ × A₂) : prodBilin b₁ b₂ p q = b₁ p.1 q.1 + b₂ p.2 q.2 := rfl

/-- A non-unital algebra homomorphism as a Lie-algebra homomorphism for the commutator bracket. -/
def nonUnitalToLieHom (e : A →ₙₐ[F] A') : A →ₗ⁅F⁆ A' where
  toLinearMap := (e : A →ₗ[F] A')
  map_lie' {x y} := by simp [Ring.lie_def]

@[simp] theorem nonUnitalToLieHom_apply (e : A →ₙₐ[F] A') (X : A) :
    nonUnitalToLieHom e X = e X := rfl

/-- `(a, c) ↦ e a + c • (1 - e 1)`: the unital extension to `A × F` of a non-unital algebra
homomorphism `e : A →ₙₐ[F] A'`. -/
def unitalExt (e : A →ₙₐ[F] A') : A × F →ₐ[F] A' :=
  AlgHom.ofLinearMap
    ((e : A →ₗ[F] A').coprod (LinearMap.toSpanSingleton F A' (1 - e 1)))
    (by simp [LinearMap.toSpanSingleton_apply])
    (fun p q => by
      have h1 : ∀ a, e a * e 1 = e a := fun a => by rw [← map_mul, mul_one]
      have h2 : ∀ a, e 1 * e a = e a := fun a => by rw [← map_mul, one_mul]
      change e (p.1 * q.1) + (p.2 * q.2) • (1 - e 1) =
        (e p.1 + p.2 • (1 - e 1)) * (e q.1 + q.2 • (1 - e 1))
      simp only [map_mul, add_mul, mul_add, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
        h1, h2, mul_one, one_mul, sub_self, smul_zero, add_zero]
      module)

@[simp] theorem unitalExt_inl (e : A →ₙₐ[F] A') (a : A) : unitalExt e (a, 0) = e a := by
  simp [unitalExt]

/-- The unit embedding `g ↦ e g + (1 - e 1)` associated with a non-unital algebra map `e`. -/
def unitsExt (e : A →ₙₐ[F] A') : Aˣ →* A'ˣ :=
  (Units.map (unitalExt e).toMonoidHom).comp
    (MulEquiv.prodUnits.symm.toMonoidHom.comp (MonoidHom.inl Aˣ Fˣ))

/-- For a unital algebra map `Φ`, `unitsExt` agrees with `Units.map Φ.toMonoidHom`. -/
theorem unitsExt_algHom (Φ : A →ₐ[F] A') :
    unitsExt (Φ : A →ₙₐ[F] A') = Units.map Φ.toMonoidHom := by
  ext g
  change Φ g + (1 : F) • (1 - Φ 1) = Φ g
  simp

theorem unitsExt_conj (e : A →ₙₐ[F] A') (g : Aˣ) (X : A) :
    e ((g : A) * X * (↑g⁻¹ : A)) = (unitsExt e g : A') * e X * (↑(unitsExt e g)⁻¹ : A') := by
  rw [← unitalExt_inl e X, ← unitalExt_inl e, ← map_inv]
  change _ = unitalExt e ((g : A), 1) * unitalExt e (X, 0) * unitalExt e ((↑g⁻¹ : A), 1)
  rw [← map_mul, ← map_mul]
  simp

theorem isNilpotent_map_nonUnital_iff (e : A →ₙₐ[F] A') (he : Function.Injective e) {X : A} :
    IsNilpotent (e X) ↔ IsNilpotent X := by
  have h : ∀ n, e (X ^ (n + 1)) = e X ^ (n + 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, map_mul, ih, ← pow_succ]
  refine ⟨fun ⟨n, hn⟩ => ⟨n + 1, he ?_⟩, fun ⟨n, hn⟩ => ⟨n + 1, ?_⟩⟩
  · rw [h, pow_succ, hn, zero_mul, map_zero]
  · rw [← h, pow_succ, hn, zero_mul, map_zero]

end NonUnitalAlg

section NonUnitalLocal

variable {F : Type*} [NontriviallyNormedField F] {A A' : Type*}
  [Ring A] [Algebra F A] [Ring A'] [Algebra F A']

/-- Semisimplicity is preserved and reflected by any injective non-unital algebra homomorphism. -/
theorem isSS_map_nonUnital_iff [FiniteDimensional F A] [FiniteDimensional F A']
    (e : A →ₙₐ[F] A') (he : Function.Injective e) {X : A} : IsSS F (e X) ↔ IsSS F X := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Module.End.IsSemisimple.minpoly_squarefree h) (LinearMap.ext fun W => he ?_)
    have key : ∀ p : Polynomial F, ∀ W, e (Polynomial.aeval (LinearMap.mulLeft F X) p W) =
        Polynomial.aeval (LinearMap.mulLeft F (e X)) p (e W) := fun p => by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => intro W; simp [hp, hq]
      | monomial n c =>
        intro W
        simp only [Polynomial.aeval_monomial, Module.algebraMap_end_eq_smul_id,
          mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
        congr 1
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
            LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, map_mul, ih]
    rw [key, minpoly.aeval]; simp
  · rw [← unitalExt_inl]
    have hprod : IsSS F (X, (0 : F)) := by
      have hm : LinearMap.mulLeft F (X, (0 : F)) =
          (LinearMap.mulLeft F X).prodMap (LinearMap.mulLeft F (0 : F)) := by
        ext <;> simp
      rw [IsSS, hm]
      exact Module.End.IsSemisimple.prodMap h (isSS_zero F)
    exact isSS_algHom (unitalExt e) hprod

/-- Regular semisimplicity is preserved and reflected by any injective non-unital algebra map. -/
theorem isRegularSS_map_nonUnital_iff [FiniteDimensional F A] [FiniteDimensional F A']
    (e : A →ₙₐ[F] A') (he : Function.Injective e) {𝔫 : LieSubalgebra F A} {𝔪 : LieSubalgebra F A'}
    (h𝔪 : ∀ Z, Z ∈ 𝔪 ↔ ∃ X ∈ 𝔫, e X = Z) (X : A) :
    IsRegularSS 𝔪 (e X) ↔ IsRegularSS 𝔫 X := by
  unfold IsRegularSS
  rw [isSS_map_nonUnital_iff e he, isLieAbelian_iff_forall_commute,
    isLieAbelian_iff_forall_commute]
  have hc : ∀ W, e W ∈ lieCentralizer 𝔪 (e X) ↔ W ∈ lieCentralizer 𝔫 X := fun W => by
    rw [mem_lieCentralizer, mem_lieCentralizer, h𝔪, ← map_mul, ← map_mul, he.eq_iff]
    simp [he.eq_iff]
  refine and_congr_right fun _ => ⟨fun h W₁ h₁ W₂ h₂ => he ?_, fun h Z₁ h₁ Z₂ h₂ => ?_⟩
  · simpa using h _ ((hc W₁).mpr h₁) _ ((hc W₂).mpr h₂)
  · obtain ⟨W₁, -, rfl⟩ := (h𝔪 _).mp (mem_lieCentralizer.mp h₁).1
    obtain ⟨W₂, -, rfl⟩ := (h𝔪 _).mp (mem_lieCentralizer.mp h₂).1
    rw [← map_mul, ← map_mul, h _ ((hc _).mp h₁) _ ((hc _).mp h₂)]

end NonUnitalLocal

/-! ## 2. Exponential compatibility and `CentralizerIso.ofNonUnital` -/

section NonUnitalCentralizerIso

variable {F : Type*} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
  {A A' : Type*}
  [Ring A] [Algebra F A] [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]
  [Ring A'] [Algebra F A'] [TopologicalSpace A'] [Module.Finite F A'] [IsModuleTopology F A']

/-- For a non-unital algebra map `e : A →ₙₐ[F] A'`, near `0` we have
`expA F (e Z) = unitalExt e (expA F Z, 1) = e (expA F Z) + (1 - e 1)`. -/
theorem eventually_expA_nonUnital (e : A →ₙₐ[F] A') :
    ∀ᶠ Z in 𝓝 (0 : A), expA F (e Z) = unitalExt e (expA F Z, 1) := by
  have := isTopologicalRing_of_moduleTopology F A
  have h1 := eventually_map_expA (F := F) (unitalExt e).toLinearMap
    (fun p n => map_pow (unitalExt e) p n)
  have h2 := eventually_map_expA (F := F) (LinearMap.fst F A F) (fun p n => Prod.pow_fst p n)
  have h3 := eventually_map_expA (F := F) (LinearMap.snd F A F) (fun p n => Prod.pow_snd p n)
  have hc : Continuous (LinearMap.inl F A F) := IsModuleTopology.continuous_of_linearMap _
  filter_upwards [hc.continuousAt.preimage_mem_nhds
    (by rw [map_zero]; exact inter_mem h1 (inter_mem h2 h3))] with Z ⟨hZ1, hZ2, hZ3⟩
  rw [← unitalExt_inl e Z]
  exact hZ1.symm.trans (congrArg (unitalExt e) (Prod.ext hZ2 (hZ3.trans (expA_zero_eq_one F))))

/-- **An injective non-unital algebra map as an isomorphism of descent data**, from `(H, 𝔫, b)`
at `1` to `(H.map (unitsExt e), 𝔪, b')` at `1` where `𝔪 = e(𝔫)`. -/
def CentralizerIso.ofNonUnital (e : A →ₙₐ[F] A') (he : Function.Injective e) (H : Subgroup Aˣ)
    {𝔫 : LieSubalgebra F A} {𝔪 : LieSubalgebra F A'} (h𝔪 : ∀ Z, Z ∈ 𝔪 ↔ ∃ X ∈ 𝔫, e X = Z)
    {b : LinearMap.BilinForm F A} {b' : LinearMap.BilinForm F A'}
    (hb : ∀ X ∈ 𝔫, ∀ Y ∈ 𝔫, b' (e X) (e Y) = b X Y) :
    CentralizerIso H 𝔫 b (H.map (unitsExt e)) 𝔪 b' 1 1 where
  lin := (e : A →ₗ[F] A')
  bijOn := by
    have h1 : lieCentralizer 𝔫 (1 : A) = 𝔫 := by ext X; simp [mem_lieCentralizer]
    have h2 : lieCentralizer 𝔪 (1 : A') = 𝔪 := by ext X; simp [mem_lieCentralizer]
    rw [Units.val_one, Units.val_one, h1, h2]
    exact ⟨fun X hX => (h𝔪 _).mpr ⟨X, hX, rfl⟩, he.injOn, fun Z hZ => (h𝔪 Z).mp hZ⟩
  map_commutator X _ Y _ := by simp
  map_bilin X hX Y hY := hb X (mem_lieCentralizer.mp hX).1 Y (mem_lieCentralizer.mp hY).1
  isNilpotent_iff X _ := isNilpotent_map_nonUnital_iff e he
  isRegularSS_iff X _ := by
    have h1 : lieCentralizer 𝔫 (1 : A) = 𝔫 := by ext Z; simp [mem_lieCentralizer]
    have h2 : lieCentralizer 𝔪 (1 : A') = 𝔪 := by ext Z; simp [mem_lieCentralizer]
    rw [Units.val_one, Units.val_one, h1, h2]
    exact isRegularSS_map_nonUnital_iff e he h𝔪 X
  map_orbitMap := by
    have := isTopologicalRing_of_moduleTopology F A
    obtain ⟨U, hU, h⟩ := exists_nhds_map_orbitMap (unitalExt e)
    obtain ⟨V, hV, h'⟩ := exists_nhds_map_orbitMap (AlgHom.fst F A F)
    have hc : Continuous (LinearMap.inl F A F) := IsModuleTopology.continuous_of_linearMap _
    refine ⟨_, hc.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact Filter.inter_mem hU hV),
      fun X _ Y _ hY => ?_⟩
    have h1 : orbitMap F (X, (0 : F)) (Y, (0 : F)) = (orbitMap F X Y, 0) :=
      Prod.ext (h' (X, 0) (Y, 0) hY.2) (by simp [orbitMap])
    have h2 := h (X, 0) (Y, 0) hY.1
    rw [h1, unitalExt_inl, unitalExt_inl, unitalExt_inl] at h2
    exact h2
  grp := unitsExt e
  grp_mapsTo g hg := by
    have hG1 : grpCentralizer H 1 = H := by
      ext u; simp [grpCentralizer, Subgroup.mem_centralizer_iff]
    have hG2 : grpCentralizer (H.map (unitsExt e)) 1 = H.map (unitsExt e) := by
      ext u; simp [grpCentralizer, Subgroup.mem_centralizer_iff]
    rw [hG1] at hg; rw [hG2]
    exact Subgroup.mem_map_of_mem _ hg
  grp_surjOn g hg := by
    have hG1 : grpCentralizer H 1 = H := by
      ext u; simp [grpCentralizer, Subgroup.mem_centralizer_iff]
    have hG2 : grpCentralizer (H.map (unitsExt e)) 1 = H.map (unitsExt e) := by
      ext u; simp [grpCentralizer, Subgroup.mem_centralizer_iff]
    rw [hG2] at hg; rw [hG1]
    exact hg
  map_conj g _ X _ := unitsExt_conj e g X

end NonUnitalCentralizerIso

/-! ## 3. Nilpotent orbits on abelian Lie subalgebras -/

section AbelianNilOrbit

variable {F : Type*} [NontriviallyNormedField F] {A : Type*} [Ring A] [Algebra F A]

/-- On an abelian Lie subalgebra `𝔤` with a nondegenerate bilinear form `b` that vanishes on
pairs `(X, N)` with `N` nilpotent commuting with `X`, every nilpotent element of `𝔤` is `0`. -/
theorem eq_zero_of_isNilpotent_of_isLieAbelian {𝔤 : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} (hnd : (restrictForm 𝔤 b).Nondegenerate)
    (hbnil : ∀ X N : A, Commute X N → IsNilpotent N → b X N = 0)
    (hab : IsLieAbelian ↥𝔤) {N : A} (hN : N ∈ 𝔤) (hnil : IsNilpotent N) : N = 0 := by
  have h0 : (⟨N, hN⟩ : ↥𝔤) = 0 := hnd.2 ⟨N, hN⟩ fun X =>
    hbnil (X : A) N (isLieAbelian_iff_forall_commute.mp hab (X : A) X.property N hN) hnil
  exact congrArg Subtype.val h0

/-- On an abelian Lie subalgebra where `0` is the only nilpotent element, `NilOrbit G 𝔤` is a
subsingleton. -/
theorem subsingleton_nilOrbit_of_isLieAbelian {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} (hnd : (restrictForm 𝔤 b).Nondegenerate)
    (hbnil : ∀ X N : A, Commute X N → IsNilpotent N → b X N = 0)
    (hab : IsLieAbelian ↥𝔤) : Subsingleton (NilOrbit G 𝔤) := by
  refine ⟨fun O₁ O₂ => ?_⟩
  induction O₁ using Quotient.inductionOn with | h X => ?_
  induction O₂ using Quotient.inductionOn with | h Y => ?_
  congr 1
  exact Subtype.ext
    ((eq_zero_of_isNilpotent_of_isLieAbelian hnd hbnil hab X.property.1 X.property.2).trans
      (eq_zero_of_isNilpotent_of_isLieAbelian hnd hbnil hab Y.property.1 Y.property.2).symm)

/-- On an abelian Lie subalgebra, `0` is regular semisimple. -/
theorem isRegularSS_zero_of_isLieAbelian {𝔤 : LieSubalgebra F A} (hab : IsLieAbelian ↥𝔤) :
    IsRegularSS 𝔤 (0 : A) :=
  ⟨isSS_zero F, by rw [lieCentralizer_zero]; exact hab⟩

end AbelianNilOrbit

end GSpinGGP
