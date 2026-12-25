/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CentralizerIso
import GSpinGGP.Foundations.ExpLocal
import TauCeti.LinearAlgebra.End.Prod

/-!
# Product-factor `CentralizerIso` and nilpotent orbits on abelian Lie subalgebras

Two general tools for product decompositions of centralizer descent data:

* `prodBilin`, `inlLieHom`, `inrLieHom`, `inlUnitsHom`, `inrUnitsHom`: the orthogonal sum of
  bilinear forms on `A₁ × A₂`, and the left/right coordinate embeddings of Lie subalgebras
  (`X ↦ (X, 0)`, `Y ↦ (0, Y)`) and unit subgroups (`u ↦ (u, 1)`, `v ↦ (1, v)`).
* `CentralizerIso.compAlgEquiv`: transport of a `CentralizerIso` across an algebra isomorphism.
* `CentralizerIso.prodInl`, `CentralizerIso.prodInr`, `nilOrbitProdInlEquiv`,
  `nilOrbitProdInrEquiv`: `CentralizerIso` from `(H₁, 𝔫₁, b₁)` at `1` to
  `(H₁ × 1, 𝔫₁ × 0, b₁ ⊕ b₂)` at `1`, and the symmetric right embedding obtained via the
  coordinate-swap algebra isomorphism.
* `eq_zero_of_isNilpotent_of_isLieAbelian`, `subsingleton_nilOrbit_of_isLieAbelian`,
  `isRegularSS_zero_of_isLieAbelian`: on an abelian Lie subalgebra with a nondegenerate bilinear
  form killing commuting nilpotents, `0` is the unique nilpotent element (so `NilOrbit` is a
  subsingleton) and `0` is regular semisimple.
-/

noncomputable section

open Filter Topology

attribute [local instance 2000] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-! ## 1. Bilinear forms and coordinate embeddings on `A₁ × A₂` -/

section ProdDefs

variable {F : Type*} [Field F] {A₁ A₂ : Type*} [Ring A₁] [Algebra F A₁] [Ring A₂] [Algebra F A₂]

/-- The orthogonal sum `b₁ ⊕ b₂` of bilinear forms on `A₁ × A₂`:
`(p, q) ↦ b₁ p.1 q.1 + b₂ p.2 q.2`. -/
def prodBilin (b₁ : LinearMap.BilinForm F A₁) (b₂ : LinearMap.BilinForm F A₂) :
    LinearMap.BilinForm F (A₁ × A₂) :=
  b₁.compl₁₂ (LinearMap.fst F A₁ A₂) (LinearMap.fst F A₁ A₂) +
    b₂.compl₁₂ (LinearMap.snd F A₁ A₂) (LinearMap.snd F A₁ A₂)

@[simp] theorem prodBilin_apply (b₁ : LinearMap.BilinForm F A₁) (b₂ : LinearMap.BilinForm F A₂)
    (p q : A₁ × A₂) : prodBilin b₁ b₂ p q = b₁ p.1 q.1 + b₂ p.2 q.2 := rfl

/-- The left coordinate Lie-algebra embedding `A₁ →ₗ⁅F⁆ A₁ × A₂`, `X ↦ (X, 0)`. -/
def inlLieHom : A₁ →ₗ⁅F⁆ A₁ × A₂ where
  toLinearMap := LinearMap.inl F A₁ A₂
  map_lie' {x y} := Prod.ext rfl (by simp [Ring.lie_def])

/-- The right coordinate Lie-algebra embedding `A₂ →ₗ⁅F⁆ A₁ × A₂`, `Y ↦ (0, Y)`. -/
def inrLieHom : A₂ →ₗ⁅F⁆ A₁ × A₂ where
  toLinearMap := LinearMap.inr F A₁ A₂
  map_lie' {x y} := Prod.ext (by simp [Ring.lie_def]) rfl

@[simp] theorem inlLieHom_apply (X : A₁) : (inlLieHom (F := F) (A₂ := A₂) X : A₁ × A₂) = (X, 0) :=
  rfl

@[simp] theorem inrLieHom_apply (Y : A₂) : (inrLieHom (F := F) (A₁ := A₁) Y : A₁ × A₂) = (0, Y) :=
  rfl

theorem inlLieHom_injective : Function.Injective (inlLieHom (F := F) (A₁ := A₁) (A₂ := A₂)) :=
  fun _ _ h => congrArg Prod.fst h

theorem inrLieHom_injective : Function.Injective (inrLieHom (F := F) (A₁ := A₁) (A₂ := A₂)) :=
  fun _ _ h => congrArg Prod.snd h

/-- The left coordinate embedding of units `A₁ˣ →* (A₁ × A₂)ˣ`, `u ↦ (u, 1)`. -/
def inlUnitsHom : A₁ˣ →* (A₁ × A₂)ˣ :=
  (MulEquiv.prodUnits (M := A₁) (N := A₂)).symm.toMonoidHom.comp (MonoidHom.inl A₁ˣ A₂ˣ)

/-- The right coordinate embedding of units `A₂ˣ →* (A₁ × A₂)ˣ`, `v ↦ (1, v)`. -/
def inrUnitsHom : A₂ˣ →* (A₁ × A₂)ˣ :=
  (MulEquiv.prodUnits (M := A₁) (N := A₂)).symm.toMonoidHom.comp (MonoidHom.inr A₁ˣ A₂ˣ)

@[simp] theorem coe_inlUnitsHom (u : A₁ˣ) :
    ((inlUnitsHom (A₂ := A₂) u : (A₁ × A₂)ˣ) : A₁ × A₂) = ((u : A₁), 1) := rfl

@[simp] theorem coe_inrUnitsHom (v : A₂ˣ) :
    ((inrUnitsHom (A₁ := A₁) v : (A₁ × A₂)ˣ) : A₁ × A₂) = (1, (v : A₂)) := rfl

@[simp] theorem coe_inlUnitsHom_inv (u : A₁ˣ) :
    (((inlUnitsHom (A₂ := A₂) u)⁻¹ : (A₁ × A₂)ˣ) : A₁ × A₂) = (((u⁻¹ : A₁ˣ) : A₁), 1) := by
  rw [← map_inv]; rfl

@[simp] theorem coe_inrUnitsHom_inv (v : A₂ˣ) :
    (((inrUnitsHom (A₁ := A₁) v)⁻¹ : (A₁ × A₂)ˣ) : A₁ × A₂) = (1, ((v⁻¹ : A₂ˣ) : A₂)) := by
  rw [← map_inv]; rfl

/-- Coordinate swap algebra isomorphism `A₁ × A₂ ≃ₐ[F] A₂ × A₁`. -/
private def algEquivProdComm (A₁ A₂ : Type*) [Ring A₁] [Algebra F A₁] [Ring A₂] [Algebra F A₂] :
    (A₁ × A₂) ≃ₐ[F] (A₂ × A₁) where
  toEquiv := Equiv.prodComm A₁ A₂
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem map_prodComm_inlLieHom (𝔫₂ : LieSubalgebra F A₂) :
    (𝔫₂.map (inlLieHom (F := F) (A₂ := A₁))).map
        (algEquivProdComm (F := F) A₂ A₁).toAlgHom.toLieHom =
      𝔫₂.map (inrLieHom (F := F) (A₁ := A₁)) := by
  ext p
  simp only [LieSubalgebra.mem_map, inlLieHom_apply, inrLieHom_apply]
  constructor
  · rintro ⟨_, ⟨Y, hY, rfl⟩, rfl⟩; exact ⟨Y, hY, rfl⟩
  · rintro ⟨Y, hY, rfl⟩; exact ⟨(Y, 0), ⟨Y, hY, rfl⟩, rfl⟩

private theorem map_prodComm_inlUnitsHom (H₂ : Subgroup A₂ˣ) :
    (H₂.map (inlUnitsHom (A₂ := A₁))).map
        (Units.map (algEquivProdComm (F := F) A₂ A₁).toMonoidHom) =
      H₂.map (inrUnitsHom (A₁ := A₁)) := by
  ext u
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, Units.ext rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨inlUnitsHom v, ⟨v, hv, rfl⟩, Units.ext rfl⟩

end ProdDefs

section ProdNilOrbit

variable {F : Type*} [NontriviallyNormedField F] {A₁ A₂ : Type*}
  [Ring A₁] [Algebra F A₁] [Ring A₂] [Algebra F A₂]

/-- `Nil(H₁, 𝔫₁) ≃ Nil(H₁ × 1, 𝔫₁ × 0)`, `X ↦ (X, 0)`. -/
def nilOrbitProdInlEquiv (H₁ : Subgroup A₁ˣ) (𝔫₁ : LieSubalgebra F A₁) :
    NilOrbit H₁ 𝔫₁ ≃
      NilOrbit (H₁.map (inlUnitsHom (A₂ := A₂))) (𝔫₁.map (inlLieHom (F := F) (A₂ := A₂))) :=
  Quotient.congr
    { toFun := fun X =>
        ⟨(X.val, 0), (LieSubalgebra.mem_map _ _ _).mpr ⟨X.val, X.property.1, rfl⟩,
          isNilpotent_prod_iff.mpr ⟨X.property.2, IsNilpotent.zero⟩⟩
      invFun := fun p =>
        ⟨p.val.1, by
            obtain ⟨X, hX, hp⟩ := (LieSubalgebra.mem_map _ _ _).mp p.property.1
            have : X = p.val.1 := congrArg Prod.fst hp
            exact this ▸ hX,
          (isNilpotent_prod_iff.mp p.property.2).1⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun p => Subtype.ext (by
        obtain ⟨X, _, hp⟩ := (LieSubalgebra.mem_map _ _ _).mp p.property.1
        exact Prod.ext rfl (show (0 : A₂) = p.val.2 from congrArg Prod.snd hp)) }
    fun X Y => by
      constructor
      · rintro ⟨g, hg, h⟩
        refine ⟨inlUnitsHom g, Subgroup.mem_map_of_mem _ hg, Prod.ext ?_ ?_⟩
        · change (g : A₁) * X.val * (↑g⁻¹ : A₁) = Y.val
          exact h
        · change (1 : A₂) * 0 * 1 = 0
          simp
      · rintro ⟨_, ⟨g, hg, rfl⟩, h⟩
        have h1 := congrArg Prod.fst h
        simp only [Prod.fst_mul, coe_inlUnitsHom, coe_inlUnitsHom_inv] at h1
        exact ⟨g, hg, h1⟩

@[simp] theorem nilOrbitProdInlEquiv_mk (H₁ : Subgroup A₁ˣ) (𝔫₁ : LieSubalgebra F A₁)
    (X : {X : A₁ // X ∈ 𝔫₁ ∧ IsNilpotent X}) :
    nilOrbitProdInlEquiv (F := F) (A₂ := A₂) H₁ 𝔫₁ (Quotient.mk _ X) =
      Quotient.mk _ ⟨(X.val, 0), (LieSubalgebra.mem_map _ _ _).mpr ⟨X.val, X.property.1, rfl⟩,
        isNilpotent_prod_iff.mpr ⟨X.property.2, IsNilpotent.zero⟩⟩ := rfl

/-- `Nil(H₂, 𝔫₂) ≃ Nil(1 × H₂, 0 × 𝔫₂)`, `Y ↦ (0, Y)`. -/
def nilOrbitProdInrEquiv (H₂ : Subgroup A₂ˣ) (𝔫₂ : LieSubalgebra F A₂) :
    NilOrbit H₂ 𝔫₂ ≃
      NilOrbit (H₂.map (inrUnitsHom (A₁ := A₁))) (𝔫₂.map (inrLieHom (F := F) (A₁ := A₁))) :=
  Quotient.congr
    { toFun := fun Y =>
        ⟨(0, Y.val), (LieSubalgebra.mem_map _ _ _).mpr ⟨Y.val, Y.property.1, rfl⟩,
          isNilpotent_prod_iff.mpr ⟨IsNilpotent.zero, Y.property.2⟩⟩
      invFun := fun p =>
        ⟨p.val.2, by
            obtain ⟨Y, hY, hp⟩ := (LieSubalgebra.mem_map _ _ _).mp p.property.1
            have : Y = p.val.2 := congrArg Prod.snd hp
            exact this ▸ hY,
          (isNilpotent_prod_iff.mp p.property.2).2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun p => Subtype.ext (by
        obtain ⟨Y, _, hp⟩ := (LieSubalgebra.mem_map _ _ _).mp p.property.1
        exact Prod.ext (show (0 : A₁) = p.val.1 from congrArg Prod.fst hp) rfl) }
    fun X Y => by
      constructor
      · rintro ⟨g, hg, h⟩
        refine ⟨inrUnitsHom g, Subgroup.mem_map_of_mem _ hg, Prod.ext ?_ ?_⟩
        · change (1 : A₁) * 0 * 1 = 0
          simp
        · change (g : A₂) * X.val * (↑g⁻¹ : A₂) = Y.val
          exact h
      · rintro ⟨_, ⟨g, hg, rfl⟩, h⟩
        have h2 := congrArg Prod.snd h
        simp only [Prod.snd_mul, coe_inrUnitsHom, coe_inrUnitsHom_inv] at h2
        exact ⟨g, hg, h2⟩

@[simp] theorem nilOrbitProdInrEquiv_mk (H₂ : Subgroup A₂ˣ) (𝔫₂ : LieSubalgebra F A₂)
    (Y : {Y : A₂ // Y ∈ 𝔫₂ ∧ IsNilpotent Y}) :
    nilOrbitProdInrEquiv (F := F) (A₁ := A₁) H₂ 𝔫₂ (Quotient.mk _ Y) =
      Quotient.mk _ ⟨(0, Y.val), (LieSubalgebra.mem_map _ _ _).mpr ⟨Y.val, Y.property.1, rfl⟩,
        isNilpotent_prod_iff.mpr ⟨IsNilpotent.zero, Y.property.2⟩⟩ := rfl

private theorem isSS_inl_iff {X : A₁} :
    IsSS F ((LinearMap.inl F A₁ A₂) X) ↔ IsSS F X := by
  have e : LinearMap.mulLeft F ((LinearMap.inl F A₁ A₂) X) =
      (LinearMap.mulLeft F X).prodMap (LinearMap.mulLeft F (0 : A₂)) := by
    ext <;> simp
  constructor
  · intro h
    rw [IsSS, e, Module.End.IsSemisimple] at h
    let _ : IsSemisimpleModule (Polynomial F) (Module.AEval'
        ((LinearMap.mulLeft F X).prodMap (LinearMap.mulLeft F (0 : A₂)))) := h
    let f : Module.AEval' (LinearMap.mulLeft F X) →ₗ[Polynomial F]
        Module.AEval' ((LinearMap.mulLeft F X).prodMap (LinearMap.mulLeft F (0 : A₂))) :=
      { toFun := fun x => Module.AEval'.of _ ((Module.AEval'.of _).symm x, 0)
        map_add' := fun x y => by
          change Module.AEval'.of _
            ((Module.AEval'.of _).symm x + (Module.AEval'.of _).symm y, 0) = _
          rw [← map_add]; exact congrArg _ (Prod.ext rfl (add_zero 0).symm)
        map_smul' := fun p x => by
          change Module.AEval'.of _ ((Polynomial.aeval (LinearMap.mulLeft F X) p)
              ((Module.AEval'.of _).symm x), 0) =
            Module.AEval'.of _ ((Polynomial.aeval
              ((LinearMap.mulLeft F X).prodMap (LinearMap.mulLeft F (0 : A₂))) p)
              ((Module.AEval'.of _).symm x, 0))
          congr 1
          induction p using Polynomial.induction_on' with
          | add p q hp hq =>
            simp only [map_add, LinearMap.add_apply]
            rw [← hp, ← hq]; exact Prod.ext rfl (add_zero 0).symm
          | monomial n a =>
            simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
              Module.End.prodMap_pow]
            change (a • ((LinearMap.mulLeft F X) ^ n) ((Module.AEval'.of _).symm x), 0) =
              a • (((LinearMap.mulLeft F X) ^ n) ((Module.AEval'.of _).symm x),
                ((LinearMap.mulLeft F (0 : A₂)) ^ n) 0)
            rw [map_zero, Prod.smul_mk, smul_zero] }
    exact IsSemisimpleModule.of_injective f fun x y hxy =>
      (Module.AEval'.of _).symm.injective (congrArg Prod.fst ((Module.AEval'.of _).injective hxy))
  · intro h
    rw [IsSS, e]
    exact Module.End.IsSemisimple.prodMap h (isSS_zero F)

private theorem isRegularSS_inl_iff (𝔫₁ : LieSubalgebra F A₁) (X : A₁) :
    IsRegularSS (𝔫₁.map (inlLieHom (F := F) (A₂ := A₂))) ((LinearMap.inl F A₁ A₂) X) ↔
      IsRegularSS 𝔫₁ X := by
  refine and_congr isSS_inl_iff ?_
  rw [isLieAbelian_iff_forall_commute, isLieAbelian_iff_forall_commute]
  have hmem : ∀ Z, (Z, (0 : A₂)) ∈ lieCentralizer (𝔫₁.map (inlLieHom (F := F) (A₂ := A₂)))
      ((LinearMap.inl F A₁ A₂) X) ↔ Z ∈ lieCentralizer 𝔫₁ X := fun Z => by
    rw [mem_lieCentralizer, mem_lieCentralizer, LieSubalgebra.mem_map]
    refine and_congr
      ⟨fun ⟨W, hW, hWZ⟩ => by have h' : W = Z := congrArg Prod.fst hWZ; rwa [← h'],
        fun h => ⟨Z, h, rfl⟩⟩
      ⟨fun h => by simpa using congrArg Prod.fst h, fun h => Prod.ext (by simpa using h) (by simp)⟩
  constructor
  · intro hab Z₁ h₁ Z₂ h₂
    simpa using congrArg Prod.fst (hab _ ((hmem Z₁).mpr h₁) _ ((hmem Z₂).mpr h₂))
  · intro hab p₁ h₁ p₂ h₂
    obtain ⟨Z₁, hZ₁, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp (mem_lieCentralizer.mp h₁).1
    obtain ⟨Z₂, hZ₂, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp (mem_lieCentralizer.mp h₂).1
    exact Prod.ext (by simpa using hab Z₁ ((hmem Z₁).mp h₁) Z₂ ((hmem Z₂).mp h₂)) (by simp)

private theorem grpCentralizer_one_local {B : Type*} [Ring B] (H : Subgroup Bˣ) :
    grpCentralizer H 1 = H := by
  ext g
  simp [grpCentralizer, Subgroup.mem_centralizer_singleton_iff]

private theorem lieCentralizer_one_local {B : Type*} [Ring B] [Algebra F B]
    (𝔫 : LieSubalgebra F B) : lieCentralizer 𝔫 (1 : B) = 𝔫 := by
  ext X
  simp [mem_lieCentralizer]

end ProdNilOrbit

/-! ## 2. `CentralizerIso` for product factors -/

section ProdCentralizerIso

variable {F : Type*} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
  {A A₁ A₂ A' : Type*}
  [Ring A] [Algebra F A] [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]
  [Ring A₁] [Algebra F A₁] [TopologicalSpace A₁] [Module.Finite F A₁] [IsModuleTopology F A₁]
  [Ring A₂] [Algebra F A₂] [TopologicalSpace A₂] [Module.Finite F A₂] [IsModuleTopology F A₂]
  [Ring A'] [Algebra F A'] [TopologicalSpace A'] [Module.Finite F A'] [IsModuleTopology F A']

/-- Compose a `CentralizerIso` on the right with an algebra isomorphism `e : A₁ ≃ₐ[F] A'`. -/
def CentralizerIso.compAlgEquiv {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} {G₁ : Subgroup A₁ˣ} {𝔤₁ : LieSubalgebra F A₁}
    {b₁ : LinearMap.BilinForm F A₁} {x : Aˣ} {y : A₁ˣ}
    (ι : CentralizerIso G 𝔤 b G₁ 𝔤₁ b₁ x y) (e : A₁ ≃ₐ[F] A')
    (b' : LinearMap.BilinForm F A') (hb : ∀ X Y, b' (e X) (e Y) = b₁ X Y) :
    CentralizerIso G 𝔤 b (G₁.map (Units.map e.toMonoidHom)) (𝔤₁.map e.toAlgHom.toLieHom) b' x
      (Units.map e.toMonoidHom y) where
  -- Step 1: linear bijection and commutator / bilinear / nilpotent transport
  lin := e.toLinearMap ∘ₗ ι.lin
  bijOn := by
    have hmem : ∀ Z : A', Z ∈ lieCentralizer (𝔤₁.map e.toAlgHom.toLieHom) (e (y : A₁)) ↔
        e.symm Z ∈ lieCentralizer 𝔤₁ (y : A₁) := fun Z => by
      rw [mem_lieCentralizer, mem_lieCentralizer, LieSubalgebra.mem_map]
      refine and_congr
        ⟨fun ⟨W, hW, hWZ⟩ => by
            have hWZ' : e W = Z := hWZ
            rwa [← hWZ', e.symm_apply_apply],
          fun h => ⟨e.symm Z, h, e.apply_symm_apply Z⟩⟩
        ⟨fun h => by
          have := congrArg e.symm h
          rw [map_mul, map_mul, e.symm_apply_apply] at this
          exact this, fun h => by
          have := congrArg e h
          rw [map_mul, map_mul, e.apply_symm_apply] at this
          exact this⟩
    refine ⟨fun X hX => ?_, fun X hX Y hY h => ι.bijOn.injOn hX hY (e.injective h),
      fun Z hZ => ?_⟩
    · change e (ι.lin X) ∈ lieCentralizer (𝔤₁.map e.toAlgHom.toLieHom) (e (y : A₁))
      rw [hmem, e.symm_apply_apply]
      exact ι.bijOn.mapsTo hX
    · obtain ⟨X, hX, hXZ⟩ := ι.bijOn.surjOn ((hmem Z).mp hZ)
      exact ⟨X, hX, by change e (ι.lin X) = Z; rw [hXZ, e.apply_symm_apply]⟩
  map_commutator := fun X hX Y hY => by
    change e (ι.lin (X * Y - Y * X)) = e (ι.lin X) * e (ι.lin Y) - e (ι.lin Y) * e (ι.lin X)
    rw [ι.map_commutator X hX Y hY, map_sub, map_mul, map_mul]
  map_bilin := fun X hX Y hY => (hb _ _).trans (ι.map_bilin X hX Y hY)
  isNilpotent_iff := fun X hX =>
    (IsNilpotent.map_iff (f := e.toAlgHom) e.injective).trans (ι.isNilpotent_iff X hX)
  -- Step 2: regular semisimple preservation across `e`
  isRegularSS_iff := fun X hX => by
    have hcent : lieCentralizer (𝔤₁.map e.toAlgHom.toLieHom) (e (y : A₁)) =
        (lieCentralizer 𝔤₁ (y : A₁)).map e.toAlgHom.toLieHom := by
      ext Z
      rw [mem_lieCentralizer, LieSubalgebra.mem_map]
      constructor
      · rintro ⟨hZ, hZc⟩
        obtain ⟨W, hW, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hZ
        refine ⟨W, mem_lieCentralizer.mpr ⟨hW, e.injective ?_⟩, rfl⟩
        rw [map_mul, map_mul]
        exact hZc
      · rintro ⟨W, hW, rfl⟩
        obtain ⟨hW₁, hWc⟩ := mem_lieCentralizer.mp hW
        exact ⟨(LieSubalgebra.mem_map _ _ _).mpr ⟨W, hW₁, rfl⟩, by
          change e (y : A₁) * e W = e W * e (y : A₁)
          rw [← map_mul, ← map_mul, hWc]⟩
    change IsRegularSS (lieCentralizer (𝔤₁.map e.toAlgHom.toLieHom) (e (y : A₁))) (e (ι.lin X)) ↔ _
    rw [hcent]
    have hreg : IsRegularSS ((lieCentralizer 𝔤₁ (y : A₁)).map e.toAlgHom.toLieHom) (e (ι.lin X)) ↔
        IsRegularSS (lieCentralizer 𝔤₁ (y : A₁)) (ι.lin X) := by
      refine and_congr
        ⟨fun h => by
          have h' : IsSS F (e.symm (e (ι.lin X))) := isSS_algHom e.symm.toAlgHom h
          rwa [e.symm_apply_apply] at h', fun h => isSS_algHom e.toAlgHom h⟩ ?_
      rw [isLieAbelian_iff_forall_commute, isLieAbelian_iff_forall_commute]
      have hmem : ∀ W, e W ∈ lieCentralizer ((lieCentralizer 𝔤₁ (y : A₁)).map e.toAlgHom.toLieHom)
          (e (ι.lin X)) ↔ W ∈ lieCentralizer (lieCentralizer 𝔤₁ (y : A₁)) (ι.lin X) := fun W => by
        rw [mem_lieCentralizer, mem_lieCentralizer, LieSubalgebra.mem_map]
        refine and_congr
          ⟨fun ⟨Z, hZ, hZW⟩ => by
              have hZW' : e Z = e W := hZW
              rwa [← e.injective hZW'],
            fun h => ⟨W, h, rfl⟩⟩
          ⟨fun h => e.injective (by rw [map_mul, map_mul]; exact h),
            fun h => by rw [← map_mul, ← map_mul, h]⟩
      constructor
      · intro hab W₁ h₁ W₂ h₂
        exact e.injective (by
          rw [map_mul, map_mul]; exact hab _ ((hmem W₁).mpr h₁) _ ((hmem W₂).mpr h₂))
      · intro hab Z₁ h₁ Z₂ h₂
        have he1 : e (e.symm Z₁) = Z₁ := e.apply_symm_apply Z₁
        have he2 : e (e.symm Z₂) = Z₂ := e.apply_symm_apply Z₂
        have h12 := congrArg e
          (hab (e.symm Z₁) ((hmem _).mp (he1.symm ▸ h₁)) (e.symm Z₂) ((hmem _).mp (he2.symm ▸ h₂)))
        simpa [map_mul, he1, he2] using h12
    exact hreg.trans (ι.isRegularSS_iff X hX)
  -- Step 3: local orbit-map and group centralizer transport
  map_orbitMap := by
    have := isTopologicalRing_of_moduleTopology F A₁
    have := isTopologicalRing_of_moduleTopology F A'
    obtain ⟨U₁, hU₁, hO₁⟩ := ι.map_orbitMap
    obtain ⟨U₂, hU₂, hO₂⟩ := exists_nhds_map_orbitMap (F := F) e.toAlgHom
    have hcont : Continuous ι.lin := IsModuleTopology.continuous_of_linearMap ι.lin
    have hU₂' : ι.lin ⁻¹' U₂ ∈ 𝓝 (0 : A) :=
      hcont.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hU₂)
    refine ⟨U₁ ∩ ι.lin ⁻¹' U₂, inter_mem hU₁ hU₂', fun X hX Y hY hYU => ?_⟩
    change e (ι.lin (orbitMap F X Y)) = orbitMap F (e (ι.lin X)) (e (ι.lin Y))
    rw [hO₁ X hX Y hY hYU.1]
    exact hO₂ (ι.lin X) (ι.lin Y) hYU.2
  grp := (Units.map e.toMonoidHom) ∘ ι.grp
  grp_mapsTo := fun g hg => by
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.mp (ι.grp_mapsTo hg)
    refine Subgroup.mem_inf.mpr ⟨Subgroup.mem_map_of_mem _ h1,
      Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    change Units.map e.toMonoidHom (ι.grp g) * Units.map e.toMonoidHom y =
      Units.map e.toMonoidHom y * Units.map e.toMonoidHom (ι.grp g)
    rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_singleton_iff.mp h2]
  grp_surjOn := fun u hu => by
    obtain ⟨⟨v, hv, rfl⟩, hvc⟩ := Subgroup.mem_inf.mp hu
    have hv' : v ∈ grpCentralizer G₁ y := Subgroup.mem_inf.mpr ⟨hv,
      Subgroup.mem_centralizer_singleton_iff.mpr (Units.ext (e.injective (by
        have := congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp hvc)
        simpa [map_mul] using this)))⟩
    obtain ⟨g, hg, hgv⟩ := ι.grp_surjOn hv'
    exact ⟨g, hg, congrArg (Units.map e.toMonoidHom) hgv⟩
  map_conj := fun g hg X hX => by
    change e (ι.lin ((g : A) * X * (↑g⁻¹ : A))) = _
    rw [ι.map_conj g hg X hX, map_mul, map_mul]
    rfl

/-- **Left coordinate embedding of descent data**: `(H₁, 𝔫₁, b₁)` at `1` is isomorphic via
`X ↦ (X, 0)` and `u ↦ (u, 1)` to `(H₁ × 1, 𝔫₁ × 0, b₁ ⊕ b₂)` at `1`. -/
def CentralizerIso.prodInl (H₁ : Subgroup A₁ˣ) (𝔫₁ : LieSubalgebra F A₁)
    (b₁ : LinearMap.BilinForm F A₁) (b₂ : LinearMap.BilinForm F A₂) :
    CentralizerIso H₁ 𝔫₁ b₁ (H₁.map (inlUnitsHom (A₂ := A₂)))
      (𝔫₁.map (inlLieHom (F := F) (A₂ := A₂))) (prodBilin b₁ b₂) 1 1 where
  -- Step 1: left coordinate inclusion and algebraic compatibility
  lin := LinearMap.inl F A₁ A₂
  bijOn := by
    rw [Units.val_one, Units.val_one, lieCentralizer_one_local, lieCentralizer_one_local]
    refine ⟨fun X hX => (LieSubalgebra.mem_map _ _ _).mpr ⟨X, hX, rfl⟩,
      fun _ _ _ _ h => congrArg Prod.fst h, fun p hp => ?_⟩
    obtain ⟨X, hX, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hp
    exact ⟨X, hX, rfl⟩
  map_commutator := fun X _ Y _ => Prod.ext rfl (by simp)
  map_bilin := fun X _ Y _ => by
    change b₁ X Y + b₂ 0 0 = b₁ X Y
    simp
  isNilpotent_iff := fun X _ => by
    change IsNilpotent ((X, (0 : A₂))) ↔ IsNilpotent X
    rw [isNilpotent_prod_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, IsNilpotent.zero⟩⟩
  isRegularSS_iff := fun X _ => by
    rw [Units.val_one, Units.val_one, lieCentralizer_one_local, lieCentralizer_one_local]
    exact isRegularSS_inl_iff 𝔫₁ X
  -- Step 2: orbit-map compatibility on `(A₁, 0)` and group inclusion `u ↦ (u, 1)`
  map_orbitMap := by
    have := isTopologicalRing_of_moduleTopology F A₁
    have h1 : {p : A₁ × A₂ | (expA F p).1 = expA F p.1} ∈ 𝓝 (0 : A₁ × A₂) :=
      eventually_map_expA (F := F) (A := A₁ × A₂)
        (LinearMap.fst F A₁ A₂) (fun p n => Prod.pow_fst p n)
    have hc : Continuous (fun Y : A₁ => ((Y, (0 : A₂)) : A₁ × A₂)) :=
      continuous_id.prodMk continuous_const
    have hneg : Continuous (fun Y : A₁ => ((-Y, (0 : A₂)) : A₁ × A₂)) :=
      continuous_neg.prodMk continuous_const
    have h0 : ((0 : A₁), (0 : A₂)) = (0 : A₁ × A₂) := rfl
    have hev : ∀ᶠ Y in 𝓝 (0 : A₁),
        (expA F ((Y, (0 : A₂)) : A₁ × A₂)).1 = expA F Y ∧
        (expA F ((-Y, (0 : A₂)) : A₁ × A₂)).1 = expA F (-Y) := by
      filter_upwards [hc.continuousAt.preimage_mem_nhds (by simpa [h0] using h1),
        hneg.continuousAt.preimage_mem_nhds (by simpa [h0] using h1)] with Y hY₁ hY₂
      exact ⟨hY₁, hY₂⟩
    obtain ⟨U, hU, hUe⟩ := hev.exists_mem
    refine ⟨U, hU, fun X _ Y _ hYU => ?_⟩
    obtain ⟨e1, e2⟩ := hUe Y hYU
    refine Prod.ext ?_ ?_
    · change orbitMap F X Y =
        (expA F ((Y, (0 : A₂)) : A₁ × A₂)).1 * X * (expA F (-((Y, (0 : A₂)) : A₁ × A₂))).1
      rw [show -((Y, (0 : A₂)) : A₁ × A₂) = (-Y, 0) from Prod.ext rfl neg_zero, e1, e2]
      rfl
    · change (0 : A₂) = _ * 0 * _
      simp
  grp := inlUnitsHom (A₂ := A₂)
  grp_mapsTo := fun g hg => by
    rw [grpCentralizer_one_local] at hg ⊢
    exact Subgroup.mem_map_of_mem _ hg
  grp_surjOn := fun u hu => by
    rw [grpCentralizer_one_local] at hu
    obtain ⟨g, hg, rfl⟩ := hu
    exact ⟨g, by rw [grpCentralizer_one_local]; exact hg, rfl⟩
  map_conj := fun g _ X _ => by
    refine Prod.ext ?_ ?_
    · change (g : A₁) * X * (↑g⁻¹ : A₁) =
        ((inlUnitsHom (A₂ := A₂) g : (A₁ × A₂)ˣ) : A₁ × A₂).1 * X *
          (((inlUnitsHom (A₂ := A₂) g)⁻¹ : (A₁ × A₂)ˣ) : A₁ × A₂).1
      rw [coe_inlUnitsHom, coe_inlUnitsHom_inv]
    · change (0 : A₂) = _ * 0 * _
      simp

/-- **Right coordinate embedding of descent data**: `(H₂, 𝔫₂, b₂)` at `1` is isomorphic via
`Y ↦ (0, Y)` and `v ↦ (1, v)` to `(1 × H₂, 0 × 𝔫₂, b₁ ⊕ b₂)` at `1` (`CentralizerIso.prodInl`
composed with the coordinate-swap algebra equivalence). -/
def CentralizerIso.prodInr (H₂ : Subgroup A₂ˣ) (𝔫₂ : LieSubalgebra F A₂)
    (b₁ : LinearMap.BilinForm F A₁) (b₂ : LinearMap.BilinForm F A₂) :
    CentralizerIso H₂ 𝔫₂ b₂ (H₂.map (inrUnitsHom (A₁ := A₁)))
      (𝔫₂.map (inrLieHom (F := F) (A₁ := A₁))) (prodBilin b₁ b₂) 1 1 :=
  let h := (CentralizerIso.prodInl (F := F) (A₂ := A₁) H₂ 𝔫₂ b₂ b₁).compAlgEquiv
    (algEquivProdComm (F := F) A₂ A₁) (prodBilin b₁ b₂)
    (fun p q => add_comm (b₁ p.2 q.2) (b₂ p.1 q.1))
  { lin := LinearMap.inr F A₁ A₂
    bijOn := by
      have hlin : (h.lin : A₂ → A₁ × A₂) = LinearMap.inr F A₁ A₂ := rfl
      simpa [hlin, map_prodComm_inlLieHom] using h.bijOn
    map_commutator := h.map_commutator
    map_bilin := h.map_bilin
    isNilpotent_iff := h.isNilpotent_iff
    isRegularSS_iff := by
      have hlin : ∀ X, h.lin X = (0, X) := fun _ => rfl
      simpa [hlin, map_prodComm_inlLieHom] using h.isRegularSS_iff
    map_orbitMap := h.map_orbitMap
    grp := inrUnitsHom (A₁ := A₁)
    grp_mapsTo := fun g hg => by
      rw [grpCentralizer_one_local] at hg ⊢
      exact Subgroup.mem_map_of_mem _ hg
    grp_surjOn := fun u hu => by
      rw [grpCentralizer_one_local] at hu
      obtain ⟨g, hg, rfl⟩ := hu
      exact ⟨g, by rw [grpCentralizer_one_local]; exact hg, rfl⟩
    map_conj := fun g _ Y _ => by
      refine Prod.ext ?_ ?_
      · change (0 : A₁) = _ * 0 * _
        simp
      · change (g : A₂) * Y * (↑g⁻¹ : A₂) =
          ((inrUnitsHom (A₁ := A₁) g : (A₁ × A₂)ˣ) : A₁ × A₂).2 * Y *
            (((inrUnitsHom (A₁ := A₁) g)⁻¹ : (A₁ × A₂)ˣ) : A₁ × A₂).2
        rw [coe_inrUnitsHom, coe_inrUnitsHom_inv] }

@[simp] theorem CentralizerIso.prodInl_lin (H₁ : Subgroup A₁ˣ) (𝔫₁ : LieSubalgebra F A₁)
    (b₁ : LinearMap.BilinForm F A₁) (b₂ : LinearMap.BilinForm F A₂) (X : A₁) :
    (CentralizerIso.prodInl (F := F) H₁ 𝔫₁ b₁ b₂).lin X = (X, 0) := rfl

@[simp] theorem CentralizerIso.prodInr_lin (H₂ : Subgroup A₂ˣ) (𝔫₂ : LieSubalgebra F A₂)
    (b₁ : LinearMap.BilinForm F A₁) (b₂ : LinearMap.BilinForm F A₂) (Y : A₂) :
    (CentralizerIso.prodInr (F := F) H₂ 𝔫₂ b₁ b₂).lin Y = (0, Y) := rfl

end ProdCentralizerIso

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
