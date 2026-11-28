/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LieHypW
import GSpinGGP.TraceFormula.SOLieFacts

/-!
# The measures of Waldspurger 2010, §7.2 (`W1Input`)

Waldspurger (*Une formule intégrale reliée à la conjecture locale de Gross–Prasad*, Compositio
Math. 146 (2010), arXiv:0902.1875v1, §7.2) uses Haar measures on `U(F)`, `H(F)` and
`U(F)H(F)` with `d(uh) = du dh`, and the quotient measure on `U(F)H(F)\G(F)`.  This file proves
the topological facts these need:

* `isClosed_UV`, `isClosed_HV`, `isClosed_UHV`: `U(F)`, `H(F)` and `U(F)H(F)` are closed in
  `GL(V)`, hence (`isClosed_Ubar`, …) in `G(F)`, and so locally compact.
-/

noncomputable section

open MeasureTheory Topology Filter Module
open scoped Pointwise

namespace GSpinGGP

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

/-! ## Closedness of `U(F)`, `H(F)` and `U(F)H(F)` -/

section Closed

theorem continuous_apply_endV (v : L.V) :
    Continuous fun X : L.EndV => L.asV X v :=
  IsModuleTopology.continuous_of_linearMap (LinearMap.applyₗ v : Module.End F L.V →ₗ[F] L.V)

theorem continuous_apply_unitV (v : L.V) :
    Continuous fun x : L.EndVˣ => L.asV (x : L.EndV) v :=
  (L.continuous_apply_endV v).comp Units.continuous_val

theorem isClosed_flagSub (k : ℕ) : IsClosed (L.flagSub k : Set L.V) :=
  Submodule.isClosed_of_finiteDimensional _

/-- **`N(F)` is closed in `GL(V)`**: `SO(V)(F)` is closed and the conditions on the flag are
closed conditions on `n`. -/
theorem isClosed_Nset : IsClosed (L.Nset : Set L.EndVˣ) := by
  have h1 : IsClosed {n : L.EndVˣ | ∀ k : ℕ, k < L.r → ∀ v ∈ L.flagSub (k + 1),
      L.asV (n : L.EndV) v - v ∈ L.flagSub k} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun v =>
      isClosed_iInter fun _ =>
        (L.isClosed_flagSub k).preimage ((L.continuous_apply_unitV v).sub continuous_const)
  have h2 : IsClosed {n : L.EndVˣ | ∀ v ∈ (bform L.QV).orthogonal (L.flagSub L.r),
      L.asV (n : L.EndV) v - v ∈ L.flagSub L.r} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      (L.isClosed_flagSub L.r).preimage ((L.continuous_apply_unitV v).sub continuous_const)
  have e : (L.Nset : Set L.EndVˣ) = (L.SOV : Set L.EndVˣ) ∩
      {n : L.EndVˣ | ∀ k : ℕ, k < L.r → ∀ v ∈ L.flagSub (k + 1),
        L.asV (n : L.EndV) v - v ∈ L.flagSub k} ∩
      {n : L.EndVˣ | ∀ v ∈ (bform L.QV).orthogonal (L.flagSub L.r),
        L.asV (n : L.EndV) v - v ∈ L.flagSub L.r} := by
    ext n
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [e]
  exact (L.isClosed_SOV.inter h1).inter h2

/-- `U = N` (the closure in `UV` only makes `N` a `Subgroup`). -/
theorem UV_eq_NsetSub : L.UV = L.NsetSub := Subgroup.closure_eq L.NsetSub

theorem isClosed_UV : IsClosed (L.UV : Set L.EndVˣ) := by
  rw [L.UV_eq_NsetSub]; exact L.isClosed_Nset

/-- **`U(F)` is closed in `G(F)`**. -/
theorem isClosed_Ubar : IsClosed (L.Ubar : Set ↥L.SOV) :=
  L.isClosed_UV.preimage continuous_subtypeVal

/-- **`H = SO(W)`, embedded in `GL(V)` by `g ↦ g ⊕ 1`, is the set of `u ∈ SO(V)` fixing `D ⊕ Z`
pointwise and preserving `W`.** -/
theorem mem_HV_iff {u : L.EndVˣ} : u ∈ L.HV ↔ u ∈ L.SOV ∧
    (∀ z : L.Zs, L.asV (u : L.EndV) (0, z) = (0, z)) ∧
    ∀ w : L.W, (L.asV (u : L.EndV) (w, 0)).2 = 0 := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨L.extU_mem_SOu hg, fun z => ?_, fun w => rfl⟩
    change L.extGrp (L.asW (g : L.EndW)) (0, z) = (0, z)
    rw [extGrp_apply, map_zero]
  · rintro ⟨hSO, hz, hw⟩
    set A : Module.End F L.W :=
      (LinearMap.fst F L.W L.Zs).comp ((L.asV (u : L.EndV)).comp (LinearMap.inl F L.W L.Zs))
    have hu : L.asV (u : L.EndV) = L.extGrp A := by
      refine LinearMap.ext fun v => ?_
      obtain ⟨w, z⟩ := v
      have e : ((w, z) : L.V) = (w, 0) + (0, z) := by simp
      rw [e, map_add, hz, extGrp_apply]
      refine Prod.ext ?_ ?_
      · simp [A]
      · simp [hw w]
    have hdet : LinearMap.det A = 1 := by
      have h := hSO.2
      change LinearMap.det (L.asV (u : L.EndV)) = 1 at h
      rw [hu, show L.extGrp A = LinearMap.prodMap A 1 from rfl, LinearMap.det_prodMap,
        map_one, mul_one] at h
      exact h
    have hA : IsUnit A := (LinearMap.isUnit_iff_isUnit_det A).2 (by rw [hdet]; exact isUnit_one)
    refine ⟨hA.unit, ⟨fun w => ?_, hdet⟩, Units.ext ?_⟩
    · have h := hSO.1 (w, 0)
      change L.QV (L.asV (u : L.EndV) (w, 0)) = L.QV (w, 0) at h
      rw [hu, extGrp_apply] at h
      simpa using h
    · change L.extGrp A = L.asV (u : L.EndV)
      exact hu.symm

/-- **`H(F)` is closed in `GL(V)`** (`mem_HV_iff`). -/
theorem isClosed_HV : IsClosed (L.HV : Set L.EndVˣ) := by
  have e : (L.HV : Set L.EndVˣ) = (L.SOV : Set L.EndVˣ) ∩
      {u : L.EndVˣ | ∀ z : L.Zs, L.asV (u : L.EndV) (0, z) = (0, z)} ∩
      {u : L.EndVˣ | ∀ w : L.W, (L.asV (u : L.EndV) (w, 0)).2 = 0} := by
    ext u
    rw [SetLike.mem_coe, L.mem_HV_iff]
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [e]
  refine (L.isClosed_SOV.inter ?_).inter ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun z => isClosed_eq (L.continuous_apply_unitV _) continuous_const
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w =>
      isClosed_eq (continuous_snd.comp (L.continuous_apply_unitV _)) continuous_const

/-- **`H(F)` is closed in `G(F)`**. -/
theorem isClosed_Hbar' : IsClosed (L.Hbar' : Set ↥L.SOV) :=
  L.isClosed_HV.preimage continuous_subtypeVal

/-- `H` normalizes `U` (`extU_conj_mem_Nset`). -/
theorem HV_le_normalizer : L.HV ≤ Subgroup.normalizer (L.UV : Set L.EndVˣ) := by
  rintro _ ⟨g, hg, rfl⟩
  rw [Subgroup.mem_normalizer_iff]
  intro n
  rw [L.UV_eq_NsetSub]
  constructor
  · exact L.extU_conj_mem_Nset hg
  · intro h
    have h' : L.extU g⁻¹ * (L.extU g * n * (L.extU g)⁻¹) * (L.extU g⁻¹)⁻¹ ∈ L.NsetSub :=
      L.extU_conj_mem_Nset ((SOu L.QW).inv_mem hg) h
    have e : L.extU g⁻¹ * (L.extU g * n * (L.extU g)⁻¹) * (L.extU g⁻¹)⁻¹ = n := by
      rw [map_inv]; group
    rw [e] at h'
    exact h'

/-- **`U H = U · H`** as a set. -/
theorem coe_UHV : (L.UHV : Set L.EndVˣ) = (L.UV : Set L.EndVˣ) * (L.HV : Set L.EndVˣ) := by
  have e : L.UHV = L.UV ⊔ L.HV := by
    have e0 : L.UHV = Subgroup.closure ((L.HV : Set L.EndVˣ) ∪ (L.UV : Set L.EndVˣ)) := by
      rw [L.UV_eq_NsetSub]; rfl
    rw [e0, Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq, sup_comm]
  rw [e, Subgroup.coe_mul_of_right_le_normalizer_left _ _ L.HV_le_normalizer]

theorem mem_UHV_iff {x : L.EndVˣ} :
    x ∈ L.UHV ↔ ∃ n ∈ L.UV, ∃ g ∈ L.SOW, x = n * L.extU g := by
  rw [← SetLike.mem_coe, L.coe_UHV]
  constructor
  · rintro ⟨n, hn, _, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨n, hn, g, hg, rfl⟩
  · rintro ⟨n, hn, g, hg, rfl⟩
    exact ⟨n, hn, _, ⟨g, hg, rfl⟩, rfl⟩

/-- The compression `X ↦ pr_W ∘ X ∘ ι_W` of an endomorphism of `V` to `W`. -/
private def compWₗ : Module.End F L.V →ₗ[F] Module.End F L.W where
  toFun X := (LinearMap.fst F L.W L.Zs).comp (X.comp (LinearMap.inl F L.W L.Zs))
  map_add' X Y := by ext; simp
  map_smul' c X := by ext; simp

private theorem continuous_compWₗ : Continuous fun X : L.EndV => compWₗ L (L.asV X) :=
  IsModuleTopology.continuous_of_linearMap (compWₗ L)

private theorem compWₗ_apply (X : Module.End F L.V) (w : L.W) : compWₗ L X w = (X (w, 0)).1 :=
  rfl

/-- `(w, 0) ∈ Z_r^⊥`. -/
theorem inl_mem_orthogonal_flagSub (w : L.W) :
    ((w, 0) : L.V) ∈ (bform L.QV).orthogonal (L.flagSub L.r) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro v hv
  change bform L.QV v (w, 0) = 0
  rw [bform_prod, L.fst_eq_zero_of_mem_flagSub hv]
  simp

/-- For `n ∈ U`, the compression of `n (A ⊕ 1)` to `W` is `A`. -/
private theorem compWₗ_mul_extGrp {n : L.EndVˣ} (hn : n ∈ L.UV) (A : Module.End F L.W) :
    compWₗ L (L.asV (n : L.EndV) * L.extGrp A) = A := by
  rw [L.UV_eq_NsetSub] at hn
  refine LinearMap.ext fun w => ?_
  rw [compWₗ_apply, mul_apply_eq_comp, extGrp_apply]
  have h := hn.2.2 _ (L.inl_mem_orthogonal_flagSub (A w))
  have h0 := L.fst_eq_zero_of_mem_flagSub h
  rw [Prod.fst_sub, sub_eq_zero] at h0
  exact h0

/-- The inverse of `n (g ⊕ 1)` is `n' (g⁻¹ ⊕ 1)` with `n' ∈ U`. -/
private theorem inv_mul_extU_eq {n : L.EndVˣ} (hn : n ∈ L.UV) {g : L.EndWˣ} (hg : g ∈ L.SOW) :
    ∃ n' ∈ L.UV, (n * L.extU g)⁻¹ = n' * L.extU g⁻¹ := by
  refine ⟨L.extU g⁻¹ * n⁻¹ * (L.extU g⁻¹)⁻¹, ?_, ?_⟩
  · rw [L.UV_eq_NsetSub] at hn ⊢
    exact L.extU_conj_mem_Nset ((SOu L.QW).inv_mem hg) (L.NsetSub.inv_mem hn)
  · simp [mul_assoc]

/-- The closed conditions on endomorphisms of `V` cutting out `N`. -/
private def nEnd : Set (Module.End F L.V) :=
  {X | (∀ v, L.QV (X v) = L.QV v) ∧ LinearMap.det X = 1 ∧
    (∀ k : ℕ, k < L.r → ∀ v ∈ L.flagSub (k + 1), X v - v ∈ L.flagSub k) ∧
    ∀ v ∈ (bform L.QV).orthogonal (L.flagSub L.r), X v - v ∈ L.flagSub L.r}

/-- The closed conditions on endomorphisms of `W` cutting out `SO(W)`. -/
private def soEndW : Set (Module.End F L.W) :=
  {A | (∀ w, L.QW (A w) = L.QW w) ∧ LinearMap.det A = 1}

private theorem isClosed_nEnd : IsClosed (nEnd L) := by
  have hQ := L.QV.isClosed_setOfPred_forall_map_app L.QV.continuous
  have hdet : IsClosed {X : Module.End F L.V | LinearMap.det X = 1} :=
    isClosed_eq TauCeti.continuous_linearMap_det continuous_const
  have hev : ∀ v : L.V, Continuous fun X : Module.End F L.V => X v - v := fun v =>
    (IsModuleTopology.continuous_of_linearMap (LinearMap.applyₗ v :
      Module.End F L.V →ₗ[F] L.V)).sub continuous_const
  have h1 : IsClosed {X : Module.End F L.V | ∀ k : ℕ, k < L.r → ∀ v ∈ L.flagSub (k + 1),
      X v - v ∈ L.flagSub k} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun v =>
      isClosed_iInter fun _ => (L.isClosed_flagSub k).preimage (hev v)
  have h2 : IsClosed {X : Module.End F L.V | ∀ v ∈ (bform L.QV).orthogonal (L.flagSub L.r),
      X v - v ∈ L.flagSub L.r} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      (L.isClosed_flagSub L.r).preimage (hev v)
  have e : nEnd L = {X | ∀ v, L.QV (X v) = L.QV v} ∩ {X | LinearMap.det X = 1} ∩
      {X : Module.End F L.V | ∀ k : ℕ, k < L.r → ∀ v ∈ L.flagSub (k + 1),
        X v - v ∈ L.flagSub k} ∩
      {X : Module.End F L.V | ∀ v ∈ (bform L.QV).orthogonal (L.flagSub L.r),
        X v - v ∈ L.flagSub L.r} := by
    ext X
    exact ⟨fun h => ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩,
      fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
  rw [e]
  exact ((hQ.inter hdet).inter h1).inter h2

private theorem isClosed_soEndW : IsClosed (soEndW L) :=
  (L.QW.isClosed_setOfPred_forall_map_app L.QW.continuous).inter
    (isClosed_eq TauCeti.continuous_linearMap_det continuous_const)

private theorem continuous_extGrp : Continuous (L.extGrp : Module.End F L.W → Module.End F L.V) := by
  have e : (L.extGrp : Module.End F L.W → Module.End F L.V) =
      fun A => L.extLie A + L.extGrp 0 := by
    funext A
    refine LinearMap.ext fun v => ?_
    simp [extGrp_apply, extLie_apply]
  rw [e]
  exact (IsModuleTopology.continuous_of_linearMap L.extLie).add continuous_const

/-- **`U(F)H(F)` is closed in `GL(V)`.**  For `x = n (g ⊕ 1)` with `n ∈ N`, `g ∈ SO(W)`, the
compression of `x` to `W` is `g` (`n` acts trivially on `Z_r^⊥ / Z_r ⊇ W`) and that of `x⁻¹`
is `g⁻¹`; so `U H` is the set of `x` with `pr_W x⁻¹ ι_W · pr_W x ι_W = 1`, `pr_W x ι_W ∈ SO(W)`
and `x (pr_W x⁻¹ ι_W ⊕ 1) ∈ N`, closed conditions on `x`. -/
theorem isClosed_UHV : IsClosed (L.UHV : Set L.EndVˣ) := by
  set c : L.EndVˣ → Module.End F L.W := fun x => compWₗ L (L.asV (x : L.EndV))
  set c' : L.EndVˣ → Module.End F L.W := fun x => compWₗ L (L.asV ((x⁻¹ : L.EndVˣ) : L.EndV))
  have hc : Continuous c := (continuous_compWₗ L).comp Units.continuous_val
  have hc' : Continuous c' := (continuous_compWₗ L).comp (Units.continuous_coe_inv (M := L.EndV))
  set S : Set L.EndVˣ := {x | c' x * c x = 1} ∩ c ⁻¹' soEndW L ∩
    (fun x => L.asV (x : L.EndV) * L.extGrp (c' x)) ⁻¹' nEnd L
  have hS : IsClosed S := by
    refine ((isClosed_eq (hc'.mul hc) continuous_const).inter
      ((isClosed_soEndW L).preimage hc)).inter ((isClosed_nEnd L).preimage ?_)
    exact (Units.continuous_val (M := L.EndV)).mul ((continuous_extGrp L).comp hc')
  suffices h : (L.UHV : Set L.EndVˣ) = S by rw [h]; exact hS
  ext x
  rw [SetLike.mem_coe, L.mem_UHV_iff]
  constructor
  · rintro ⟨n, hn, g, hg, rfl⟩
    obtain ⟨n', hn', hinv⟩ := L.inv_mul_extU_eq hn hg
    have hcx : c (n * L.extU g) = L.asW (g : L.EndW) := compWₗ_mul_extGrp L hn _
    have hcx' : c' (n * L.extU g) = L.asW ((g⁻¹ : L.EndWˣ) : L.EndW) := by
      change compWₗ L (L.asV (((n * L.extU g)⁻¹ : L.EndVˣ) : L.EndV)) = _
      rw [hinv]
      exact compWₗ_mul_extGrp L hn' _
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show c' _ * c _ = 1
      rw [hcx, hcx']
      exact Units.inv_mul g
    · show c _ ∈ soEndW L
      rw [hcx]
      exact ⟨hg.1, hg.2⟩
    · show L.asV ((n * L.extU g : L.EndVˣ) : L.EndV) * L.extGrp (c' _) ∈ nEnd L
      rw [hcx']
      have e : L.asV ((n * L.extU g : L.EndVˣ) : L.EndV) *
          L.extGrp (L.asW ((g⁻¹ : L.EndWˣ) : L.EndW)) = L.asV (n : L.EndV) := by
        change L.asV (n : L.EndV) * L.extGrp (L.asW (g : L.EndW)) *
          L.extGrp (L.asW ((g⁻¹ : L.EndWˣ) : L.EndW)) = _
        rw [mul_assoc, ← map_mul, show L.asW (g : L.EndW) * L.asW ((g⁻¹ : L.EndWˣ) : L.EndW) = 1
          from Units.mul_inv g, map_one, mul_one]
      rw [e]
      rw [L.UV_eq_NsetSub] at hn
      exact ⟨hn.1.1, hn.1.2, hn.2.1, hn.2.2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨hQ, hdet, hf1, hf2⟩ := h3
    set X := L.asV (x : L.EndV) * L.extGrp (c' x) with hX
    have hXu : IsUnit X :=
      (LinearMap.isUnit_iff_isUnit_det X).2 (by rw [hdet]; exact isUnit_one)
    have hAu : IsUnit (c x) :=
      (LinearMap.isUnit_iff_isUnit_det _).2 (by rw [h2.2]; exact isUnit_one)
    refine ⟨hXu.unit, ?_, hAu.unit, ⟨h2.1, h2.2⟩, Units.ext ?_⟩
    · rw [L.UV_eq_NsetSub]
      exact ⟨⟨hQ, hdet⟩, hf1, hf2⟩
    change L.asV (x : L.EndV) = X * L.extGrp (c x)
    rw [hX, mul_assoc, ← map_mul, show c' x * c x = 1 from h1, map_one, mul_one]

/-- **`U(F)H(F)` is closed in `G(F)`**. -/
theorem isClosed_UHbar : IsClosed (L.UHbar : Set ↥L.SOV) :=
  L.isClosed_UHV.preimage continuous_subtypeVal

end Closed

/-! ## Topological instances -/

section Instances

instance instSecondCountableTopologySOV : SecondCountableTopology ↥L.SOV :=
  subgroup_secondCountableTopology F L.EndV L.SOV

instance instLocallyCompactSpaceUbar : LocallyCompactSpace ↥L.Ubar :=
  L.isClosed_Ubar.locallyCompactSpace

instance instLocallyCompactSpaceHbar' : LocallyCompactSpace ↥L.Hbar' :=
  L.isClosed_Hbar'.locallyCompactSpace

instance instLocallyCompactSpaceUHbar : LocallyCompactSpace ↥L.UHbar :=
  L.isClosed_UHbar.locallyCompactSpace

instance instSecondCountableTopologyUbar : SecondCountableTopology ↥L.Ubar :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

instance instSecondCountableTopologyHbar' : SecondCountableTopology ↥L.Hbar' :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

instance instSecondCountableTopologyUHbar : SecondCountableTopology ↥L.UHbar :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

example : IsTopologicalGroup ↥L.UHbar := inferInstance
example : T2Space ↥L.UHbar := inferInstance

end Instances

/-! ## `U(F) × H(F) ≅ U(F)H(F)` -/

section Decomp

private def cW (x : L.EndVˣ) : Module.End F L.W := compWₗ L (L.asV (x : L.EndV))

private def cW' (x : L.EndVˣ) : Module.End F L.W :=
  compWₗ L (L.asV ((x⁻¹ : L.EndVˣ) : L.EndV))

private theorem continuous_cW : Continuous (cW L) :=
  (continuous_compWₗ L).comp Units.continuous_val

private theorem continuous_cW' : Continuous (cW' L) :=
  (continuous_compWₗ L).comp (Units.continuous_coe_inv (M := L.EndV))

private theorem cW_mul_extU {n : L.EndVˣ} (hn : n ∈ L.UV) (g : L.EndWˣ) :
    cW L (n * L.extU g) = L.asW (g : L.EndW) :=
  compWₗ_mul_extGrp L hn _

private theorem cW'_mul_extU {n : L.EndVˣ} (hn : n ∈ L.UV) {g : L.EndWˣ} (hg : g ∈ L.SOW) :
    cW' L (n * L.extU g) = L.asW ((g⁻¹ : L.EndWˣ) : L.EndW) := by
  obtain ⟨n', hn', hinv⟩ := L.inv_mul_extU_eq hn hg
  change compWₗ L (L.asV (((n * L.extU g)⁻¹ : L.EndVˣ) : L.EndV)) = _
  rw [hinv]
  exact compWₗ_mul_extGrp L hn' _

private theorem decomp (x : ↥L.UHbar) :
    ∃ n ∈ L.UV, ∃ g ∈ L.SOW, ((x : ↥L.SOV) : L.EndVˣ) = n * L.extU g :=
  L.mem_UHV_iff.1 x.2

/-- The `SO(W)`-component of an element of `U(F)H(F)`. -/
private def gW (x : ↥L.UHbar) : L.EndWˣ where
  val := cW L ((x : ↥L.SOV) : L.EndVˣ)
  inv := cW' L ((x : ↥L.SOV) : L.EndVˣ)
  val_inv := by
    obtain ⟨n, hn, g, hg, hx⟩ := decomp L x
    change cW L ((x : ↥L.SOV) : L.EndVˣ) * cW' L ((x : ↥L.SOV) : L.EndVˣ) =
      (1 : Module.End F L.W)
    rw [hx, cW_mul_extU L hn, cW'_mul_extU L hn hg]
    exact Units.mul_inv g
  inv_val := by
    obtain ⟨n, hn, g, hg, hx⟩ := decomp L x
    change cW' L ((x : ↥L.SOV) : L.EndVˣ) * cW L ((x : ↥L.SOV) : L.EndVˣ) =
      (1 : Module.End F L.W)
    rw [hx, cW_mul_extU L hn, cW'_mul_extU L hn hg]
    exact Units.inv_mul g

private theorem gW_eq {x : ↥L.UHbar} {n : L.EndVˣ} (hn : n ∈ L.UV) {g : L.EndWˣ}
    (hx : ((x : ↥L.SOV) : L.EndVˣ) = n * L.extU g) : gW L x = g :=
  Units.ext (by change cW L _ = _; rw [hx, cW_mul_extU L hn]; rfl)

/-- **`(u, h) ↦ u h` is a homeomorphism `U(F) × H(F) ≅ U(F)H(F)`** (W1 §7.2: `H` normalizes `U`
and `U ∩ H = 1`): the `H`-component of `x = u h` is the compression of `x` to `W`, a continuous
function of `x` (`isClosed_UHV`). -/
theorem exists_homeomorph_Ubar_prod_Hbar' :
    ∃ e : ↥L.Ubar × ↥L.Hbar' ≃ₜ ↥L.UHbar, ∀ p, e p =
      Subgroup.inclusion L.Ubar_le_UHbar p.1 * Subgroup.inclusion L.Hbar'_le_UHbar p.2 := by
  have hgW : ∀ x : ↥L.UHbar, gW L x ∈ L.SOW := fun x => by
    obtain ⟨n, hn, g, hg, hx⟩ := decomp L x
    rw [gW_eq L hn hx]
    exact hg
  let hpart : ↥L.UHbar → ↥L.Hbar' := fun x =>
    ⟨⟨L.extU (gW L x), L.extU_mem_SOu (hgW x)⟩, ⟨gW L x, hgW x, rfl⟩⟩
  have hhpart : Continuous hpart := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    rw [Units.continuous_iff]
    exact ⟨(continuous_extGrp L).comp
        ((continuous_cW L).comp (continuous_subtypeVal.comp continuous_subtypeVal)),
      (continuous_extGrp L).comp
        ((continuous_cW' L).comp (continuous_subtypeVal.comp continuous_subtypeVal))⟩
  have hu : ∀ x : ↥L.UHbar, (x : ↥L.SOV) * ((hpart x : ↥L.SOV))⁻¹ ∈ L.Ubar := fun x => by
    obtain ⟨n, hn, g, hg, hx⟩ := decomp L x
    show ((x : ↥L.SOV) : L.EndVˣ) * (L.extU (gW L x))⁻¹ ∈ L.UV
    rw [gW_eq L hn hx, hx, mul_inv_cancel_right]
    exact hn
  let upart : ↥L.UHbar → ↥L.Ubar := fun x => ⟨(x : ↥L.SOV) * ((hpart x : ↥L.SOV))⁻¹, hu x⟩
  have hupart : Continuous upart :=
    Continuous.subtype_mk (continuous_subtypeVal.mul
      (continuous_subtypeVal.comp hhpart).inv) _
  have hpart_mul : ∀ p : ↥L.Ubar × ↥L.Hbar',
      hpart (Subgroup.inclusion L.Ubar_le_UHbar p.1 * Subgroup.inclusion L.Hbar'_le_UHbar p.2) =
        p.2 := by
    rintro ⟨u, h⟩
    obtain ⟨g, hg, hgh⟩ := h.2
    replace hgh : L.extU g = ((h : ↥L.SOV) : L.EndVˣ) := hgh
    have hx : (((Subgroup.inclusion L.Ubar_le_UHbar u * Subgroup.inclusion L.Hbar'_le_UHbar h :
        ↥L.UHbar) : ↥L.SOV) : L.EndVˣ) = ((u : ↥L.SOV) : L.EndVˣ) * L.extU g := by
      change ((u : ↥L.SOV) : L.EndVˣ) * ((h : ↥L.SOV) : L.EndVˣ) = _
      rw [← hgh]
    refine Subtype.ext (Subtype.ext ?_)
    change L.extU (gW L _) = ((h : ↥L.SOV) : L.EndVˣ)
    rw [gW_eq L u.2 hx, hgh]
  refine ⟨{ toFun := fun p => Subgroup.inclusion L.Ubar_le_UHbar p.1 *
              Subgroup.inclusion L.Hbar'_le_UHbar p.2
            invFun := fun x => (upart x, hpart x)
            left_inv := fun p => ?_
            right_inv := fun x => ?_
            continuous_toFun := ?_
            continuous_invFun := hupart.prodMk hhpart }, fun p => rfl⟩
  · refine Prod.ext ?_ (hpart_mul p)
    refine Subtype.ext ?_
    change (_ : ↥L.SOV) * ((hpart _ : ↥L.SOV))⁻¹ = (p.1 : ↥L.SOV)
    rw [hpart_mul p]
    change (p.1 : ↥L.SOV) * (p.2 : ↥L.SOV) * (p.2 : ↥L.SOV)⁻¹ = _
    rw [mul_inv_cancel_right]
  · refine Subtype.ext ?_
    change (x : ↥L.SOV) * ((hpart x : ↥L.SOV))⁻¹ * (hpart x : ↥L.SOV) = x
    rw [inv_mul_cancel_right]
  · exact ((Subgroup.continuous_inclusion _).comp continuous_fst).mul
      ((Subgroup.continuous_inclusion _).comp continuous_snd)

end Decomp

end LuoDatum

end GSpinGGP
