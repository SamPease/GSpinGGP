/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CentralizerIsoProd
import GSpinGGP.TraceFormula.TxExpChart
import GSpinGGP.TraceFormula.FixCentralizerProduct
import GSpinGGP.TraceFormula.JHatIdealSumFactor

/-!
# Nested ideal sums and regularity at `centProd (y', t₁, t₂)`

Let `x ∈ GSpin(W)(F)` be semisimple with `W'_x` nondegenerate, `d' = d.restrictFix x hx`,
`Φ : C(W'_x) × C(V'_x) → C(W) × C(V)` the algebra embedding, `j : W ↪ V` the canonical isometry,
and `y = centProd (y', t₁, t₂) = fixEmbed(y') · (t₁, incl t₂) ∈ G_x(F)` with `y'`, `t₁`, `t₂`
semisimple, `W'_{t₁} = W'_{t₂} = W'_x`, and `G_y ⊆ G_x`.

In the semisimple descent at `diag x` (Beuzart-Plessis, Astérisque 418, §3.2, p. 63, and (11.1.1),
p. 234; Waldspurger 2010, Compositio Math. 146, §3.1 and §4.3), the centralizer splits as
`G_y = centProd (G'_{y'} × (T_x)_{t₁} × (T_x)_{t₂})` and its Lie algebra decomposes as nested
commuting ideals

  `𝔤_y = Φ(𝔤'_{y'}) ⊕ (𝔰_{x, t₁} × 0) ⊕ (0 × map j (𝔰_{x, t₂}))`.

## Main statements

* `GGPData.isSS_centProd`, `GGPData.exists_centProd_of_commute_centProd`: semisimplicity and group
  splitting at `y = centProd (y', t₁, t₂)`.
* `GGPData.lieTxTracelessFst`, `GGPData.lieTxTracelessSnd`, `GGPData.lieTxTracelessPair`,
  `GGPData.isIdealSum_centProd_outer`, `GGPData.isIdealSum_centProd_inner`: the nested `IsIdealSum`
  decomposition of `𝔤_y`.
* `GGPData.IsGoodCentProd`, `GGPData.TxFactor`, `GGPData.txFactorFst`, `GGPData.txFactorSnd`:
  bundled good-point hypotheses and unified treatment of the two embedded torus factors.
* `GGPData.isRegularSS_txT_iff`, `GGPData.isRegularSS_centProd_add_iff`,
  `GGPData.isRegularSS_centProd`: regular semisimplicity splits across the three factors.
-/

noncomputable section

open CliffordAlgebra Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

section CentProd

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)}
variable (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

local notation "d'" => d.restrictFix x hx

set_option quotPrecheck false in
local notation "Φ" =>
  (CliffordAlgebra.map (GGPData.fixIsoW _ x)).prodMap (CliffordAlgebra.map (GGPData.fixIsoV _ hx))

local notation "j" => CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)

omit [IsUltrametricDist F] in
/-- `torusPairHom (t₁, t₂)` commutes with `Φ b` in `d.ambient` for `t₁, t₂ ∈ T_x(F)`. -/
theorem commute_torusPairHom_fixAmb (t₁ t₂ : ↥(d.torusOf x)) (b : (d').ambient) :
    Commute (((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) : d.ambient) (Φ b) := by
  have hf₁ : fixedSub x ≤ fixedSub (t₁ : ↥(GSpin d.QW)) := fun w hw => by
    simpa [fixedSub, sub_eq_zero] using t₁.property.2 w hw
  have hf₂ : fixedSub x ≤ fixedSub (t₂ : ↥(GSpin d.QW)) := fun w hw => by
    simpa [fixedSub, sub_eq_zero] using t₂.property.2 w hw
  have h1 := congrArg Prod.fst (d.commute_fixAmb_of_fixedSub_le hx hf₁ b).eq
  have h2 := congrArg Prod.snd (d.commute_fixAmb_of_fixedSub_le hx hf₂ b).eq
  exact Prod.ext h1 h2

/-- **Group centralizer splitting at `y = centProd (y', t₁, t₂)`**: for semisimple `x`,
semisimple `t₁, t₂ ∈ T_x(F)` with `W'_{t₁} = W'_{t₂} = W'_x`, and `G_y ⊆ G_x`, every element of
`G_y` is `centProd (a', s₁, s₂)` with `a' ∈ G'_{y'}`, `s₁ ∈ (T_x)_{t₁}`, and `s₂ ∈ (T_x)_{t₂}`
(`range_centProd`, `centProd_eq_one_iff`, `commute_of_commute_specP_of_fixes`). -/
theorem exists_centProd_of_commute_centProd
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (d.txU t₁ : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (d.txU t₂ : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g)
    {g : ↥d.G} (hg : g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g) :
    ∃ a' : ↥(d').G, ∃ s₁ s₂ : ↥(d.torusOf x),
      g = d.centProd hx (a', (s₁, s₂)) ∧
      a' * y' = y' * a' ∧ s₁ * t₁ = t₁ * s₁ ∧ s₂ * t₂ = t₂ * s₂ := by
  -- Step 1: `g ∈ G_x = range (centProd hx)`
  have hgx : g ∈ (d.centProd hx).range := by
    rw [d.range_centProd hx hxss]
    exact Subgroup.mem_centralizer_singleton_iff.mpr (hcent g hg)
  obtain ⟨⟨a', s₁, s₂⟩, rfl⟩ := hgx
  -- Step 2: the commutator `[(a', s₁, s₂), (y', t₁, t₂)]` lies in `ker (centProd hx)`
  have hcomm_ker : d.centProd hx ((a' * y' * a'⁻¹ * y'⁻¹, (s₁ * t₁ * s₁⁻¹ * t₁⁻¹,
      s₂ * t₂ * s₂⁻¹ * t₂⁻¹))) = 1 := by
    have e : ((a' * y' * a'⁻¹ * y'⁻¹, (s₁ * t₁ * s₁⁻¹ * t₁⁻¹, s₂ * t₂ * s₂⁻¹ * t₂⁻¹)) :
        ↥(d').G × (↥(d.torusOf x) × ↥(d.torusOf x))) =
        (a', (s₁, s₂)) * (y', (t₁, t₂)) * (a', (s₁, s₂))⁻¹ * (y', (t₁, t₂))⁻¹ := by
      ext <;> rfl
    rw [e, map_mul, map_mul, map_mul, map_inv, map_inv, hg]
    group
  obtain ⟨c₁, c₂, ha', hs₁, hs₂⟩ := (d.centProd_eq_one_iff hx _ _).mp hcomm_ker
  -- Step 3: `sᵢ ∈ T_x` fixes `W'_{tᵢ} = W'_x` and `P(sᵢ)` commutes with `P(tᵢ)`, so `sᵢ tᵢ = tᵢ sᵢ`
  have hcomm_tx : ∀ (s t : ↥(d.torusOf x)) (c : Fˣ),
      fixedSub (t : ↥(GSpin d.QW)) = fixedSub x →
      IsSS F (d.txU t : CliffordAlgebra d.QW) →
      ((s * t * s⁻¹ * t⁻¹ : ↥(d.torusOf x)) : ↥(GSpin d.QW)) = scalarGSpin d.QW c⁻¹ →
      s * t = t * s ∧ c = 1 := by
    intro s t c hf htss hs
    have hP : Commute (specP d.QW (s : ↥(GSpin d.QW))) (specP d.QW (t : ↥(GSpin d.QW))) := by
      have h1 := congrArg (specP d.QW) hs
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, specP_scalarGSpin] at h1
      change specP d.QW (s : ↥(GSpin d.QW)) * specP d.QW (t : ↥(GSpin d.QW)) =
        specP d.QW (t : ↥(GSpin d.QW)) * specP d.QW (s : ↥(GSpin d.QW))
      calc specP d.QW (s : ↥(GSpin d.QW)) * specP d.QW (t : ↥(GSpin d.QW))
          = (specP d.QW (s : ↥(GSpin d.QW)) * specP d.QW (t : ↥(GSpin d.QW)) *
              (specP d.QW (s : ↥(GSpin d.QW)))⁻¹ * (specP d.QW (t : ↥(GSpin d.QW)))⁻¹) *
              (specP d.QW (t : ↥(GSpin d.QW)) * specP d.QW (s : ↥(GSpin d.QW))) := by group
        _ = 1 * (specP d.QW (t : ↥(GSpin d.QW)) * specP d.QW (s : ↥(GSpin d.QW))) := by
          rw [h1, inv_one]
        _ = _ := one_mul _
    have hst : Commute (s : ↥(GSpin d.QW)) (t : ↥(GSpin d.QW)) :=
      commute_of_commute_specP_of_fixes d.nondeg (t : ↥(GSpin d.QW)) htss hP
        (fun v hv => s.property.2 v (hf ▸ hv))
    have hst' : s * t = t * s := Subtype.ext hst.eq
    have hc1 : scalarGSpin d.QW c⁻¹ = 1 := by rw [← hs, hst']; simp
    have hc : c = 1 := inv_eq_one.mp (scalarGSpin_injective d.QW (hc1.trans (map_one _).symm))
    exact ⟨hst', hc⟩
  obtain ⟨hst₁, rfl⟩ := hcomm_tx s₁ t₁ c₁ hf₁ ht₁ss hs₁
  obtain ⟨hst₂, rfl⟩ := hcomm_tx s₂ t₂ c₂ hf₂ ht₂ss hs₂
  rw [scalarPair_one_one] at ha'
  have hay' : a' * y' = y' * a' := by
    calc a' * y' = (a' * y' * a'⁻¹ * y'⁻¹) * (y' * a') := by group
      _ = 1 * (y' * a') := by rw [ha']
      _ = y' * a' := one_mul _
  exact ⟨a', s₁, s₂, rfl, hay', hst₁, hst₂⟩

/-- The embedded first `T_x`-factor `𝔰_{x, t₁} × 0` inside `d.ambient = C(W) × C(V)`. -/
def lieTxTracelessFst (x : ↥(GSpin d.QW)) (t₁ : ↥(d.torusOf x)) : LieSubalgebra F d.ambient :=
  (d.txS t₁).map (nonUnitalToLieHom (NonUnitalAlgHom.inl F _ _))

/-- The embedded second `T_x`-factor `0 × map j (𝔰_{x, t₂})` inside `d.ambient = C(W) × C(V)`. -/
def lieTxTracelessSnd (x : ↥(GSpin d.QW)) (t₂ : ↥(d.torusOf x)) : LieSubalgebra F d.ambient :=
  (d.txS t₂).map (nonUnitalToLieHom
    ((NonUnitalAlgHom.inr F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)).comp
      (j : CliffordAlgebra d.QW →ₙₐ[F] CliffordAlgebra d.QV)))

/-- The combined `T_x × T_x`-factor `𝔰_{x, t₁} × map j (𝔰_{x, t₂})` inside `d.ambient`. -/
def lieTxTracelessPair (x : ↥(GSpin d.QW)) (t₁ t₂ : ↥(d.torusOf x)) :
    LieSubalgebra F d.ambient where
  carrier := {Z | Z.1 ∈ d.txS t₁ ∧ ∃ S₂ ∈ d.txS t₂, Z.2 = j S₂}
  add_mem' := by
    rintro X Y ⟨hX1, S₁, hS₁, hX2⟩ ⟨hY1, S₂, hS₂, hY2⟩
    exact ⟨add_mem hX1 hY1, S₁ + S₂, add_mem hS₁ hS₂, by
      change X.2 + Y.2 = _; rw [hX2, hY2, map_add]⟩
  zero_mem' := ⟨zero_mem _, 0, zero_mem _, (map_zero _).symm⟩
  smul_mem' := by
    rintro c X ⟨hX1, S, hS, hX2⟩
    exact ⟨Submodule.smul_mem _ c hX1, c • S, Submodule.smul_mem _ c hS, by
      change c • X.2 = _; rw [hX2, map_smul]⟩
  lie_mem' := by
    rintro X Y ⟨hX1, S₁, hS₁, hX2⟩ ⟨hY1, S₂, hS₂, hY2⟩
    refine ⟨(d.txS t₁).lie_mem hX1 hY1, ⁅S₁, S₂⁆, (d.txS t₂).lie_mem hS₁ hS₂, ?_⟩
    change X.2 * Y.2 - Y.2 * X.2 = j (S₁ * S₂ - S₂ * S₁)
    rw [hX2, hY2, map_sub, map_mul, map_mul]

omit [IsUltrametricDist F] in
/-- Any `S₁ ∈ 𝔱_x` commutes with `Φ₁(b₁)` for every `b₁ ∈ C(W'_x)`, and `map j S₂` (`S₂ ∈ 𝔱_x`)
commutes with `Φ₂(b₂)` for every `b₂ ∈ C(V'_x)`. -/
theorem commute_lieTx_fixAmb {S₁ S₂ : CliffordAlgebra d.QW}
    (hS₁ : S₁ ∈ d.lieTx x) (hS₂ : S₂ ∈ d.lieTx x) (b : (d').ambient) :
    Commute ((S₁, j S₂) : d.ambient) (Φ b) := by
  have h1 : ∀ w, Commute S₁ (ι d.QW (d.fixIsoW x w)) := fun w => by
    have h := ι_adV (mem_lieTx.mp hS₁).1 (d.fixIsoW x w)
    rw [(mem_lieTx.mp hS₁).2.2 _ (d.fixIsoW_mem x w), map_zero] at h
    exact sub_eq_zero.mp h.symm
  have hW : ∀ a, Commute S₁ (CliffordAlgebra.map (d.fixIsoW x) a) := fun a => by
    induction a using CliffordAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes]; exact (Algebra.commutes r S₁).symm
    | ι w => rw [CliffordAlgebra.map_apply_ι]; exact h1 w
    | mul _ _ ha₁ ha₂ => rw [map_mul]; exact ha₁.mul_right ha₂
    | add _ _ ha₁ ha₂ => rw [map_add]; exact ha₁.add_right ha₂
  have h2 : ∀ v : (d').V, Commute (j S₂) (ι d.QV (d.fixIsoV hx v)) := by
    rintro ⟨w, z⟩
    have hZ : Commute (j S₂) (ι d.QV (0, z)) := by
      have hS2e : S₂ ∈ evenOdd d.QW 0 := by
        rw [← even_toSubmodule]; exact (mem_lieTx.mp hS₂).1.1
      exact map_even_commute_ι (QuadraticMap.Isometry.inl d.QW d.QZ) hS2e fun u => by
        simp [QuadraticMap.polar]
    have hWw : Commute (j S₂) (ι d.QV (d.fixIsoW x w, 0)) := by
      have h := ι_adV (mem_lieTx.mp hS₂).1 (d.fixIsoW x w)
      rw [(mem_lieTx.mp hS₂).2.2 _ (d.fixIsoW_mem x w), map_zero] at h
      have hc := (show Commute S₂ (ι d.QW (d.fixIsoW x w)) from sub_eq_zero.mp h.symm).map j
      simpa [CliffordAlgebra.map_apply_ι] using hc
    have hv : ι d.QV (d.fixIsoV hx (w, z)) = ι d.QV (d.fixIsoW x w, 0) + ι d.QV (0, z) := by
      rw [← map_add]; congr 1
      rw [fixIsoV_apply]; exact Prod.ext (add_zero _).symm (zero_add _).symm
    rw [hv]
    exact hWw.add_right hZ
  have hV : ∀ a, Commute (j S₂) (CliffordAlgebra.map (d.fixIsoV hx) a) := fun a => by
    induction a using CliffordAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm
    | ι v => rw [CliffordAlgebra.map_apply_ι]; exact h2 v
    | mul _ _ ha₁ ha₂ => rw [map_mul]; exact ha₁.mul_right ha₂
    | add _ _ ha₁ ha₂ => rw [map_add]; exact ha₁.add_right ha₂
  exact Prod.ext (hW b.1).eq (hV b.2).eq

omit [IsUltrametricDist F] in
/-- Specialization of `exists_lieCentralizer_fixAmb_mul_unit_sub` to `y = centProd (y', t₁, t₂)`. -/
private theorem exists_lieCentralizer_centProd_sub (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    {X : d.ambient} (hX : X ∈ d.lie)
    (hcx : (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) * X =
      X * (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient))
    (hcy : (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient) * X =
      X * (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)) :
    ∃ Y ∈ lieCentralizer (d').lie ((y' : (d').ambientˣ) : (d').ambient),
      (∀ b, Commute (X - Φ Y) (Φ b)) ∧
        Commute (X - Φ Y) (((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) : d.ambient) := by
  have hycoe : (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient) =
      Φ ((y' : (d').ambientˣ) : (d').ambient) *
        (((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) : d.ambient) := by
    rw [centProd_apply, Subgroup.coe_mul, Units.val_mul]; rfl
  exact d.exists_lieCentralizer_fixAmb_mul_unit_sub hx y'
    ((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) (d.commute_torusPairHom_fixAmb hx t₁ t₂)
    hX hcx (hycoe ▸ hcy)

omit [IsUltrametricDist F] in
/-- Conjugation by `centProd (a', s₁, s₂)` acts on `Φ Y'` as `Φ(a' Y' a'⁻¹)`. -/
theorem centProd_conj_fixAmb (a' : ↥(d').G) (s₁ s₂ : ↥(d.torusOf x)) (Y' : (d').ambient) :
    (((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ) : d.ambient) * Φ Y' *
      ((((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) =
    Φ (((a' : (d').ambientˣ) : (d').ambient) * Y' *
      (((a' : (d').ambientˣ)⁻¹ : (d').ambientˣ) : (d').ambient)) := by
  have hcoe : ((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ) =
      ((d.fixEmbed hx a' : ↥d.G) : d.ambientˣ) *
        ((d.torusPairHom (s₁, s₂) : ↥d.G) : d.ambientˣ) :=
    congrArg Subtype.val (centProd_apply d hx a' (s₁, s₂))
  rw [hcoe, units_conj_mul_eq_left _ _ (d.commute_torusPairHom_fixAmb hx s₁ s₂ Y'),
    map_mul, map_mul]
  rfl

omit [IsUltrametricDist F] in
/-- Conjugation by `centProd (a', s₁, s₂)` acts on `(S₁, j S₂)` as
`(s₁ S₁ s₁⁻¹, j (s₂ S₂ s₂⁻¹))`. -/
private theorem centProd_conj_txPair (a' : ↥(d').G) (s₁ s₂ : ↥(d.torusOf x))
    {S₁ S₂ : CliffordAlgebra d.QW} (hS₁ : S₁ ∈ d.lieTx x) (hS₂ : S₂ ∈ d.lieTx x) :
    (((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ) : d.ambient) * (S₁, j S₂) *
      ((((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) =
    ((d.txU s₁ : CliffordAlgebra d.QW) * S₁ * (↑(d.txU s₁)⁻¹ : CliffordAlgebra d.QW),
      j ((d.txU s₂ : CliffordAlgebra d.QW) * S₂ * (↑(d.txU s₂)⁻¹ : CliffordAlgebra d.QW))) := by
  have hcoe : ((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ) =
      ((d.torusPairHom (s₁, s₂) : ↥d.G) : d.ambientˣ) *
        ((d.fixEmbed hx a' : ↥d.G) : d.ambientˣ) :=
    (congrArg Subtype.val (centProd_apply d hx a' (s₁, s₂))).trans
      (Units.ext (d.commute_torusPairHom_fixAmb hx s₁ s₂ _).eq.symm)
  rw [hcoe, units_conj_mul_eq_left _ _ (d.commute_lieTx_fixAmb hx hS₁ hS₂ _).symm, map_mul, map_mul]
  rfl

omit [IsUltrametricDist F] in
/-- `CliffordAlgebra.map (inl d.QW d.QZ) : C(W) → C(V)` is injective. -/
theorem inl_injective : Function.Injective j :=
  map_injective_of_injective _
    (injective_of_isNondeg (QuadraticMap.Isometry.inl d.QW d.QZ) d.nondeg)

/-- Disjointness `Φ(𝔤'_{y'}) ∩ (𝔰_{x, t₁} × map j 𝔰_{x, t₂}) = 0`. -/
private theorem disjoint_lieMapFixAmb_lieTxTracelessPair (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x)) :
    Disjoint (d.lieMapFixAmb hx y').toSubmodule (d.lieTxTracelessPair x t₁ t₂).toSubmodule := by
  refine Submodule.disjoint_def.mpr fun Z hZ1 hZ2 => ?_
  obtain ⟨Y', hY', rfl⟩ := (d.mem_lieMapFixAmb hx y').mp hZ1
  obtain ⟨h1, S₂, hS₂, h2⟩ := hZ2
  have hYc : ∀ b, Commute (Φ Y') (Φ b) := fun b => by
    rw [show Φ Y' = ((Φ Y').1, j S₂) from Prod.ext rfl h2]
    exact d.commute_lieTx_fixAmb hx h1.1.1 hS₂.1.1 b
  obtain ⟨r₁, r₂, rfl⟩ := d.eq_algebraMap_of_commute_fixAmb hx (mem_lieCentralizer.mp hY').1 hYc
  have hr1 : algebraMap F (CliffordAlgebra d.QW) r₁ = 0 :=
    Submodule.disjoint_def.mp (disjoint_span_one_soSub d.QW) _
      (by rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ r₁ (Submodule.subset_span rfl)) h1.1.2
  have hr2' : S₂ = algebraMap F (CliffordAlgebra d.QW) r₂ := d.inl_injective (by
    rw [← h2]; change algebraMap F (CliffordAlgebra d.QV) r₂ = j (algebraMap F _ r₂)
    exact (AlgHom.commutes j r₂).symm)
  have hr2 : algebraMap F (CliffordAlgebra d.QW) r₂ = 0 :=
    Submodule.disjoint_def.mp (disjoint_span_one_soSub d.QW) _
      (by rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ r₂ (Submodule.subset_span rfl)) (hr2' ▸ hS₂.1.2)
  refine Prod.ext ?_ ?_
  · change CliffordAlgebra.map (d.fixIsoW x) (algebraMap F _ r₁) = 0
    rw [AlgHom.commutes]; exact hr1
  · change CliffordAlgebra.map (d.fixIsoV hx) (algebraMap F _ r₂) = 0
    rw [AlgHom.commutes, ← AlgHom.commutes j r₂, hr2, map_zero]

omit [IsUltrametricDist F] in
/-- The scalar pair `(r₁, r₂)` lies in `𝔤_y` for every `y`. -/
theorem scalar_mem_lieCentralizer (d₀ : GGPData F) (y : d₀.ambient) (r₁ r₂ : F) :
    ((algebraMap F _ r₁, algebraMap F _ r₂) : d₀.ambient) ∈ lieCentralizer d₀.lie y := by
  have h₁ : algebraMap F (CliffordAlgebra d₀.QW) r₁ ∈ gspin d₀.QW := by
    rw [Algebra.algebraMap_eq_smul_one]; exact (gspin d₀.QW).smul_mem r₁ (one_mem_gspin d₀.QW)
  have h₂ : algebraMap F (CliffordAlgebra d₀.QV) r₂ ∈ gspin d₀.QV := by
    rw [Algebra.algebraMap_eq_smul_one]; exact (gspin d₀.QV).smul_mem r₂ (one_mem_gspin d₀.QV)
  exact mem_lieCentralizer.mpr
    ⟨⟨h₁, h₂⟩, Prod.ext (Algebra.commutes r₁ y.1).symm (Algebra.commutes r₂ y.2).symm⟩

/-- Inclusion `Φ(𝔤'_{y'}) ⊔ (𝔰_{x, t₁} × map j 𝔰_{x, t₂}) ≤ 𝔤_y`. -/
private theorem sup_le_toSubmodule_lieCentralizer_centProd
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x)) :
    (d.lieMapFixAmb hx y').toSubmodule ⊔ (d.lieTxTracelessPair x t₁ t₂).toSubmodule ≤
      (lieCentralizer d.lie
        (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)).toSubmodule := by
  have hycoe : (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient) =
      Φ ((y' : (d').ambientˣ) : (d').ambient) *
        (((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) : d.ambient) := by
    rw [centProd_apply, Subgroup.coe_mul, Units.val_mul]; rfl
  refine sup_le (fun Z hZ => ?_) (fun Z hZ => ?_)
  · obtain ⟨Y', hY', rfl⟩ := (d.mem_lieMapFixAmb hx y').mp hZ
    obtain ⟨hY'l, hY'y⟩ := mem_lieCentralizer.mp hY'
    refine mem_lieCentralizer.mpr
      ⟨⟨map_mem_gspin_of_isNondeg _ (d').nondeg hY'l.1,
        map_mem_gspin_of_isNondeg _ (d').nondeg_QV hY'l.2⟩, ?_⟩
    rw [hycoe]
    have hcΦ : Commute (Φ ((y' : (d').ambientˣ) : (d').ambient)) (Φ Y') := by
      rw [Commute, SemiconjBy, ← map_mul, ← map_mul, hY'y]
    exact (Commute.mul_left hcΦ (d.commute_torusPairHom_fixAmb hx t₁ t₂ Y')).eq
  · obtain ⟨h1, S₂, hS₂, h2⟩ := hZ
    have hZeq : Z = (Z.1, j S₂) := Prod.ext rfl h2
    refine mem_lieCentralizer.mpr ⟨⟨(mem_lieTx.mp h1.1.1).1,
      h2 ▸ map_mem_gspin_of_isNondeg _ d.nondeg (mem_lieTx.mp hS₂.1.1).1⟩, ?_⟩
    rw [hycoe, hZeq]
    have hc1 :=
      (d.commute_lieTx_fixAmb hx h1.1.1 hS₂.1.1 ((y' : (d').ambientˣ) : (d').ambient)).symm
    have hc2 : Commute (((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) : d.ambient)
        (Z.1, j S₂) :=
      Prod.ext (mem_lieCentralizer.mp h1).2 (by
        change j (d.txU t₂ : CliffordAlgebra d.QW) * j S₂ = j S₂ * j _
        rw [← map_mul, ← map_mul, (mem_lieCentralizer.mp hS₂).2]; rfl)
    exact (hc1.mul_left hc2).eq

/-- Unpackaged form of `exists_centProd_of_commute_centProd` for `g ∈ grpCentralizer d.G y`. -/
theorem exists_centProd_of_mem_grpCentralizer
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (d.txU t₁ : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (d.txU t₂ : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g)
    {g : d.ambientˣ}
    (hg : g ∈ grpCentralizer d.G ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ)) :
    ∃ (a' : ↥(d').G) (s₁ s₂ : ↥(d.torusOf x)),
      g = ((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ) ∧
      a' * y' = y' * a' ∧ s₁ * t₁ = t₁ * s₁ ∧ s₂ * t₂ = t₂ * s₂ := by
  obtain ⟨hgG, hgc⟩ := Subgroup.mem_inf.mp hg
  have hg' : (⟨g, hgG⟩ : ↥d.G) * d.centProd hx (y', (t₁, t₂)) =
      d.centProd hx (y', (t₁, t₂)) * ⟨g, hgG⟩ :=
    Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp hgc)
  obtain ⟨a', s₁, s₂, heq, ha', hs₁, hs₂⟩ :=
    d.exists_centProd_of_commute_centProd hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent
      (g := ⟨g, hgG⟩) hg'
  exact ⟨a', s₁, s₂, congrArg Subtype.val heq, ha', hs₁, hs₂⟩

omit [IsUltrametricDist F] in
/-- `d.bilin` is the product bilinear form of `cliffTraceBilin d.QW` and `cliffTraceBilin d.QV`. -/
private theorem bilin_eq_prodBilin :
    d.bilin = prodBilin (cliffTraceBilin d.QW) (cliffTraceBilin d.QV) := by
  refine LinearMap.ext₂ fun X Y => ?_
  rw [bilin_apply, prodBilin_apply, trace_mulLeft_prod]
  rfl

omit [IsUltrametricDist F] in
/-- `cliffTraceBilin d.QV` pulled back along `C(W) ↪ C(V)` is `2^(2r+1) · cliffTraceBilin d.QW`. -/
private theorem cliffTraceBilin_map_inl (X Y : CliffordAlgebra d.QW) :
    cliffTraceBilin d.QV (j X) (j Y) = (2 : F) ^ (2 * d.r + 1) * cliffTraceBilin d.QW X Y := by
  change LinearMap.trace F (CliffordAlgebra d.QV) (LinearMap.mulLeft F (_ * _)) =
    (2 : F) ^ (2 * d.r + 1) * LinearMap.trace F (CliffordAlgebra d.QW) (LinearMap.mulLeft F (X * Y))
  rw [← map_mul, trace_mulLeft_eq_two_pow_mul_scalarTrace,
    trace_mulLeft_eq_two_pow_mul_scalarTrace, scalarTrace_map]
  simp only [Module.finrank_prod, Module.finrank_fin_fun, pow_add]
  ring

omit [IsUltrametricDist F] in
/-- Inner orthogonality: `(𝔰_{x, t₁} × 0) ⊥ (0 × map j 𝔰_{x, t₂})` for `d.bilin`. -/
theorem bilin_orth_centProd_inner (t₁ t₂ : ↥(d.torusOf x)) :
    ∀ a ∈ d.lieTxTracelessFst x t₁, ∀ c ∈ d.lieTxTracelessSnd x t₂,
      d.bilin a c = 0 ∧ d.bilin c a = 0 := by
  intro a ha c hc
  obtain ⟨S₁, -, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp ha
  obtain ⟨S₂, -, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hc
  have h1 : ((S₁, (0 : CliffordAlgebra d.QV)) : d.ambient) * ((0 : CliffordAlgebra d.QW), j S₂) =
      0 := Prod.ext (mul_zero _) (zero_mul _)
  have h2 : (((0 : CliffordAlgebra d.QW), j S₂) : d.ambient) * (S₁, (0 : CliffordAlgebra d.QV)) =
      0 := Prod.ext (zero_mul _) (mul_zero _)
  exact ⟨by
      change LinearMap.trace F d.ambient
        (LinearMap.mulLeft F (((S₁, 0) : d.ambient) * (0, j S₂))) = 0
      rw [h1, LinearMap.mulLeft_zero_eq_zero, map_zero],
    by
      change LinearMap.trace F d.ambient
        (LinearMap.mulLeft F (((0, j S₂) : d.ambient) * (S₁, 0))) = 0
      rw [h2, LinearMap.mulLeft_zero_eq_zero, map_zero]⟩

omit [IsUltrametricDist F] in
/-- `s ∈ (T_x)_t` iff `s` commutes with `t` in `T_x(F)`. -/
private theorem mem_txH_iff {t s : ↥(d.torusOf x)} : d.txU s ∈ d.txH t ↔ s * t = t * s := by
  refine Subgroup.mem_inf.trans ((and_iff_right ⟨s, s.property, rfl⟩).trans
    (Subgroup.mem_centralizer_singleton_iff.trans
      ⟨fun h => Subtype.ext (Subtype.ext h), fun h => ?_⟩))
  exact congrArg (fun k : ↥(d.torusOf x) => d.txU k) h

/-- `G_y` for `y = centProd (y', t₁, t₂)`. -/
abbrev cpG (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x)) : Subgroup d.ambientˣ :=
  grpCentralizer d.G ((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ)

omit [IsUltrametricDist F] in
/-- `centProd (1, s₁, s₂) ∈ G_y` whenever `s₁` commutes with `t₁` and `s₂` commutes with `t₂`. -/
private theorem centProd_mem_cpG {y' : ↥(d').G} {t₁ t₂ : ↥(d.torusOf x)} (s₁ s₂ : ↥(d.torusOf x))
    (h₁ : s₁ * t₁ = t₁ * s₁) (h₂ : s₂ * t₂ = t₂ * s₂) :
    ((d.centProd hx (1, (s₁, s₂)) : ↥d.G) : d.ambientˣ) ∈ d.cpG hx y' t₁ t₂ := by
  refine Subgroup.mem_inf.mpr ⟨Subtype.property _, Subgroup.mem_centralizer_singleton_iff.mpr
    (congrArg Subtype.val (?_ : d.centProd hx _ * d.centProd hx _ = _ * _))⟩
  rw [← map_mul, ← map_mul]
  exact congrArg _ (Prod.ext (by simp) (Prod.ext h₁ h₂))

/-- **A torus factor**: `𝔰_{x, t}` embedded into `d.ambient` via an injective non-unital algebra
homomorphism `e` with image `𝔪`, scaling `cliffTraceBilin d.QW` by `c ≠ 0`, and matching the
conjugation actions of `(T_x)_t` and `G`. -/
structure TxFactor (t : ↥(d.torusOf x)) (G : Subgroup d.ambientˣ) (𝔪 : LieSubalgebra F d.ambient)
    where
  e : CliffordAlgebra d.QW →ₙₐ[F] d.ambient
  inj : Function.Injective e
  c : F
  c_ne : c ≠ 0
  mem : ∀ Z, Z ∈ 𝔪 ↔ ∃ X ∈ d.txS t, e X = Z
  bilin : ∀ X Y, d.bilin (e X) (e Y) = c * cliffTraceBilin d.QW X Y
  conj₁ : ∀ h ∈ d.txH t, ∃ g ∈ G, ∀ X ∈ d.txS t,
    e ((h : CliffordAlgebra d.QW) * X * (↑h⁻¹ : CliffordAlgebra d.QW)) =
      (g : d.ambient) * e X * (↑g⁻¹ : d.ambient)
  conj₂ : ∀ g ∈ G, ∃ h ∈ d.txH t, ∀ X ∈ d.txS t,
    e ((h : CliffordAlgebra d.QW) * X * (↑h⁻¹ : CliffordAlgebra d.QW)) =
      (g : d.ambient) * e X * (↑g⁻¹ : d.ambient)

/-- The bundled good-point hypotheses at `y = centProd (y', t₁, t₂)`. -/
structure IsGoodCentProd (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x)) : Prop where
  xss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
  yss : IsSS F ((y' : (d').ambientˣ) : (d').ambient)
  fix₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x
  fix₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x
  ss₁ : IsSS F (d.txU t₁ : CliffordAlgebra d.QW)
  ss₂ : IsSS F (d.txU t₂ : CliffordAlgebra d.QW)
  cent : ∀ g : ↥d.G, g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
    g * d.diag x = d.diag x * g

/-- **Inner ideal sum**: `(𝔰_{x, t₁} × map j 𝔰_{x, t₂}) = (𝔰_{x, t₁} × 0) ⊕ (0 × map j 𝔰_{x, t₂})`
as an `IsIdealSum` under `G_y` (`IsIdealSum.of_mul_eq_zero`). -/
theorem isIdealSum_centProd_inner
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (d.txU t₁ : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (d.txU t₂ : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g) :
    IsIdealSum (d.cpG hx y' t₁ t₂) (d.lieTxTracelessPair x t₁ t₂)
      (d.lieTxTracelessFst x t₁) (d.lieTxTracelessSnd x t₂) := by
  -- Step 1: direct sum, disjointness, and zero mutual products in `C(W) × C(V)`
  have hsum : (d.lieTxTracelessPair x t₁ t₂).toSubmodule =
      (d.lieTxTracelessFst x t₁).toSubmodule ⊔ (d.lieTxTracelessSnd x t₂).toSubmodule := by
    apply le_antisymm
    · rintro Z ⟨h1, S₂, hS₂, h2⟩
      refine Submodule.mem_sup.mpr ⟨(Z.1, 0),
        (LieSubalgebra.mem_map _ _ _).mpr ⟨Z.1, h1, rfl⟩,
        (0, j S₂), (LieSubalgebra.mem_map _ _ _).mpr ⟨S₂, hS₂, rfl⟩,
        Prod.ext (add_zero _) (by change 0 + j S₂ = Z.2; rw [zero_add, h2])⟩
    · refine sup_le ?_ ?_
      · intro Z hZ
        obtain ⟨S₁, hS₁, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hZ
        exact ⟨hS₁, 0, zero_mem _, (map_zero j).symm⟩
      · intro Z hZ
        obtain ⟨S₂, hS₂, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hZ
        exact ⟨zero_mem _, S₂, hS₂, rfl⟩
  have hdisj : Disjoint (d.lieTxTracelessFst x t₁).toSubmodule
      (d.lieTxTracelessSnd x t₂).toSubmodule := by
    refine Submodule.disjoint_def.mpr fun Z h1 h2 => ?_
    obtain ⟨S₁, -, hZ1⟩ := (LieSubalgebra.mem_map _ _ _).mp h1
    obtain ⟨S₂, -, hZ2⟩ := (LieSubalgebra.mem_map _ _ _).mp h2
    exact Prod.ext (congrArg Prod.fst hZ2).symm (congrArg Prod.snd hZ1).symm
  have hmul : ∀ a ∈ d.lieTxTracelessFst x t₁, ∀ c ∈ d.lieTxTracelessSnd x t₂,
      a * c = 0 ∧ c * a = 0 := by
    intro a ha c hc
    obtain ⟨S₁, -, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp ha
    obtain ⟨S₂, -, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hc
    exact ⟨Prod.ext (mul_zero _) (zero_mul _), Prod.ext (zero_mul _) (mul_zero _)⟩
  -- Step 2: `G_y`-stability and independent conjugation on each factor via `centProd_conj_txPair`
  have hsplit := fun g hg =>
    d.exists_centProd_of_mem_grpCentralizer hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent (g := g) hg
  have hconj_fst : ∀ (a' : ↥(d').G) (s₁ s₂ : ↥(d.torusOf x)) {S₁ : CliffordAlgebra d.QW},
      S₁ ∈ d.lieTx x →
      (((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ) : d.ambient) *
        (S₁, (0 : CliffordAlgebra d.QV)) *
        ((((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) =
      ((d.txU s₁ : CliffordAlgebra d.QW) * S₁ * (↑(d.txU s₁)⁻¹ : CliffordAlgebra d.QW), 0) := by
    intro a' s₁ s₂ S₁ hS₁
    simpa [map_zero] using d.centProd_conj_txPair hx a' s₁ s₂ hS₁ (zero_mem _)
  have hconj_snd : ∀ (a' : ↥(d').G) (s₁ s₂ : ↥(d.torusOf x)) {S₂ : CliffordAlgebra d.QW},
      S₂ ∈ d.lieTx x →
      (((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ) : d.ambient) *
        ((0 : CliffordAlgebra d.QW), j S₂) *
        ((((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) =
      (0, j ((d.txU s₂ : CliffordAlgebra d.QW) * S₂ * (↑(d.txU s₂)⁻¹ : CliffordAlgebra d.QW))) := by
    intro a' s₁ s₂ S₂ hS₂
    simpa using d.centProd_conj_txPair hx a' s₁ s₂ (zero_mem _) hS₂
  refine IsIdealSum.of_mul_eq_zero hsum hdisj
    (fun a ha c hc => (hmul a ha c hc).1) (fun a ha c hc => (hmul a ha c hc).2)
    (fun g hg Y hY => ?_) (fun g hg Z hZ => ?_) (fun g₁ hg₁ g₂ hg₂ => ?_)
  · obtain ⟨a', s₁, s₂, rfl, -, hs₁, -⟩ := hsplit g hg
    obtain ⟨S₁, hS₁, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hY
    change _ * (S₁, (0 : CliffordAlgebra d.QV)) * _ ∈ _
    rw [hconj_fst a' s₁ s₂ hS₁.1.1]
    exact (LieSubalgebra.mem_map _ _ _).mpr
      ⟨_, d.conj_mem_txS t₁ _ (d.mem_txH_iff.mpr hs₁) S₁ hS₁, rfl⟩
  · obtain ⟨a', s₁, s₂, rfl, -, -, hs₂⟩ := hsplit g hg
    obtain ⟨S₂, hS₂, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hZ
    change _ * ((0 : CliffordAlgebra d.QW), j S₂) * _ ∈ _
    rw [hconj_snd a' s₁ s₂ hS₂.1.1]
    exact (LieSubalgebra.mem_map _ _ _).mpr
      ⟨_, d.conj_mem_txS t₂ _ (d.mem_txH_iff.mpr hs₂) S₂ hS₂, rfl⟩
  · obtain ⟨a₁, s₁, s₂, rfl, -, hs₁, -⟩ := hsplit g₁ hg₁
    obtain ⟨a₂, u₁, u₂, rfl, -, -, hu₂⟩ := hsplit g₂ hg₂
    refine ⟨_, d.centProd_mem_cpG hx s₁ u₂ hs₁ hu₂, fun Y hY => ?_, fun Z hZ => ?_⟩
    · obtain ⟨S₁, hS₁, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hY
      change _ * (S₁, (0 : CliffordAlgebra d.QV)) * _ = _ * (S₁, (0 : CliffordAlgebra d.QV)) * _
      rw [hconj_fst 1 s₁ u₂ hS₁.1.1, hconj_fst a₁ s₁ s₂ hS₁.1.1]
    · obtain ⟨S₂, hS₂, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hZ
      change _ * ((0 : CliffordAlgebra d.QW), j S₂) * _ =
        _ * ((0 : CliffordAlgebra d.QW), j S₂) * _
      rw [hconj_snd 1 s₁ u₂ hS₂.1.1, hconj_snd a₂ u₁ u₂ hS₂.1.1]

/-- Conjugation by `G_y` acts on both torus factors via `(T_x)_{t₁}` and `(T_x)_{t₂}`. -/
private theorem exists_txH_of_mem_cpG {d : GGPData F} {x : ↥(GSpin d.QW)}
    {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)} {y' : ↥(d.restrictFix x hx).G}
    {t₁ t₂ : ↥(d.torusOf x)} (h : d.IsGoodCentProd hx y' t₁ t₂) {g : d.ambientˣ}
    (hg : g ∈ d.cpG hx y' t₁ t₂) :
    ∃ h₁ ∈ d.txH t₁, ∃ h₂ ∈ d.txH t₂, ∀ S₁ ∈ d.lieTx x, ∀ S₂ ∈ d.lieTx x,
      (g : d.ambient) * (S₁, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂) *
          (↑g⁻¹ : d.ambient) =
        ((h₁ : CliffordAlgebra d.QW) * S₁ * (↑h₁⁻¹ : CliffordAlgebra d.QW),
          CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
            ((h₂ : CliffordAlgebra d.QW) * S₂ * (↑h₂⁻¹ : CliffordAlgebra d.QW))) := by
  obtain ⟨a', s₁, s₂, rfl, -, h₁, h₂⟩ := d.exists_centProd_of_mem_grpCentralizer hx h.xss y' t₁ t₂
    h.fix₁ h.fix₂ h.ss₁ h.ss₂ h.cent hg
  exact ⟨_, d.mem_txH_iff.mpr h₁, _, d.mem_txH_iff.mpr h₂, fun _ hS₁ _ hS₂ =>
    d.centProd_conj_txPair hx a' s₁ s₂ hS₁ hS₂⟩

/-- The first torus factor, `S ↦ (S, 0)`, with form-scaling constant `c = 1`. -/
def txFactorFst {d : GGPData F} {x : ↥(GSpin d.QW)}
    {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)} {y' : ↥(d.restrictFix x hx).G}
    {t₁ t₂ : ↥(d.torusOf x)} (h : d.IsGoodCentProd hx y' t₁ t₂) :
    d.TxFactor t₁ (d.cpG hx y' t₁ t₂) (d.lieTxTracelessFst x t₁) where
  e := NonUnitalAlgHom.inl F _ _
  inj _ _ he := congrArg Prod.fst he
  c := 1
  c_ne := one_ne_zero
  mem _ := LieSubalgebra.mem_map _ _ _
  bilin X Y := by
    change d.bilin (X, 0) (Y, 0) = _
    rw [d.bilin_eq_prodBilin]; simp [prodBilin_apply]
  conj₁ := by
    rintro g hg
    obtain ⟨⟨s, hs, rfl⟩, -⟩ := Subgroup.mem_inf.mp hg
    refine ⟨_, d.centProd_mem_cpG hx ⟨s, hs⟩ 1 (d.mem_txH_iff.mp hg) (by simp), fun S hS => ?_⟩
    have := d.centProd_conj_txPair hx 1 ⟨s, hs⟩ 1 hS.1.1 (zero_mem _)
    simp only [map_zero, mul_zero, zero_mul] at this
    exact this.symm
  conj₂ g hg := by
    obtain ⟨h₁, hh₁, _, _, hc⟩ := exists_txH_of_mem_cpG h hg
    refine ⟨h₁, hh₁, fun S hS => ?_⟩
    have := hc S hS.1.1 0 (zero_mem _)
    simp only [map_zero, mul_zero, zero_mul] at this
    exact this.symm

/-- The second torus factor, `S ↦ (0, j S)`, with form-scaling constant `c = 2^(2r+1)`. -/
def txFactorSnd {d : GGPData F} {x : ↥(GSpin d.QW)}
    {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)} {y' : ↥(d.restrictFix x hx).G}
    {t₁ t₂ : ↥(d.torusOf x)} (h : d.IsGoodCentProd hx y' t₁ t₂) :
    d.TxFactor t₂ (d.cpG hx y' t₁ t₂) (d.lieTxTracelessSnd x t₂) where
  e := (NonUnitalAlgHom.inr F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)).comp
    (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) :
      CliffordAlgebra d.QW →ₙₐ[F] CliffordAlgebra d.QV)
  inj _ _ he := d.inl_injective (congrArg Prod.snd he)
  c := 2 ^ (2 * d.r + 1)
  c_ne := pow_ne_zero _ two_ne_zero
  mem _ := LieSubalgebra.mem_map _ _ _
  bilin X Y := by
    change d.bilin (0, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) X)
      (0, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) Y) = _
    rw [d.bilin_eq_prodBilin, prodBilin_apply, ← d.cliffTraceBilin_map_inl]; simp
  conj₁ := by
    rintro g hg
    obtain ⟨⟨s, hs, rfl⟩, -⟩ := Subgroup.mem_inf.mp hg
    refine ⟨_, d.centProd_mem_cpG hx 1 ⟨s, hs⟩ (by simp) (d.mem_txH_iff.mp hg), fun S hS => ?_⟩
    have := d.centProd_conj_txPair hx 1 1 ⟨s, hs⟩ (zero_mem _) hS.1.1
    simp only [mul_zero, zero_mul] at this
    exact this.symm
  conj₂ g hg := by
    obtain ⟨_, _, h₂, hh₂, hc⟩ := exists_txH_of_mem_cpG h hg
    refine ⟨h₂, hh₂, fun S hS => ?_⟩
    have := hc 0 (zero_mem _) S hS.1.1
    simp only [mul_zero, zero_mul] at this
    exact this.symm

/-- `IsGoodCentProd` yields the inner ideal sum. -/
theorem IsGoodCentProd.inner {d : GGPData F} {x : ↥(GSpin d.QW)}
    {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)} {y' : ↥(d.restrictFix x hx).G}
    {t₁ t₂ : ↥(d.torusOf x)} (h : d.IsGoodCentProd hx y' t₁ t₂) :
    IsIdealSum (d.cpG hx y' t₁ t₂) (d.lieTxTracelessPair x t₁ t₂)
      (d.lieTxTracelessFst x t₁) (d.lieTxTracelessSnd x t₂) :=
  d.isIdealSum_centProd_inner hx h.xss y' t₁ t₂ h.fix₁ h.fix₂ h.ss₁ h.ss₂ h.cent

omit [IsUltrametricDist F] in
/-- `Zᵢ = rᵢ · 1 + Sᵢ` with `(r₁, r₂)` absorbed into the first factor `Φ(Y')`. -/
theorem exists_scalar_split {d : GGPData F} {x : ↥(GSpin d.QW)}
    {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)} {t₁ t₂ : ↥(d.torusOf x)}
    {Z₁ Z₂ : CliffordAlgebra d.QW} (hZ₁ : Z₁ ∈ d.txT t₁) (hZ₂ : Z₂ ∈ d.txT t₂) :
    ∃ r₁ r₂ : F, ∃ S₁ ∈ d.txS t₁, ∃ S₂ ∈ d.txS t₂,
      r₁ • (1 : CliffordAlgebra d.QW) + S₁ = Z₁ ∧ r₂ • (1 : CliffordAlgebra d.QW) + S₂ = Z₂ ∧
      ∀ Y' : (d.restrictFix x hx).ambient,
        ((CliffordAlgebra.map (d.fixIsoW x)).prodMap (CliffordAlgebra.map (d.fixIsoV hx))) Y' +
            (Z₁, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) Z₂) =
          ((CliffordAlgebra.map (d.fixIsoW x)).prodMap (CliffordAlgebra.map (d.fixIsoV hx)))
              (Y' + (algebraMap F _ r₁, algebraMap F _ r₂)) +
            ((S₁, 0) + (0, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) S₂)) := by
  obtain ⟨a₁, ha₁, S₁, hS₁, rfl⟩ := Submodule.mem_sup.mp
    ((d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent _).le hZ₁)
  obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp ha₁
  obtain ⟨a₂, ha₂, S₂, hS₂, rfl⟩ := Submodule.mem_sup.mp
    ((d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent _).le hZ₂)
  obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp ha₂
  refine ⟨r₁, r₂, S₁, hS₁, S₂, hS₂, rfl, rfl, fun Y' => ?_⟩
  set Ψ := (CliffordAlgebra.map (d.fixIsoW x)).prodMap (CliffordAlgebra.map (d.fixIsoV hx))
  have hs : Ψ ((algebraMap F _ r₁, algebraMap F _ r₂) : (d.restrictFix x hx).ambient) =
      (r₁ • (1 : CliffordAlgebra d.QW), r₂ • (1 : CliffordAlgebra d.QV)) :=
    Prod.ext
      ((AlgHom.commutes (CliffordAlgebra.map (d.fixIsoW x)) r₁).trans
        (Algebra.algebraMap_eq_smul_one r₁))
      ((AlgHom.commutes (CliffordAlgebra.map (d.fixIsoV hx)) r₂).trans
        (Algebra.algebraMap_eq_smul_one r₂))
  rw [map_add Ψ, hs, map_add, map_smul, map_one, add_assoc]
  exact congrArg _ (Prod.ext (by simp) (by simp))

end CentProd

section Ultrametric

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)}
variable (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

local notation "d'" => d.restrictFix x hx

set_option quotPrecheck false in
local notation "Φ" =>
  (CliffordAlgebra.map (GGPData.fixIsoW _ x)).prodMap (CliffordAlgebra.map (GGPData.fixIsoV _ hx))

local notation "j" => CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)

/-- `centProd (y', t₁, t₂)` is semisimple whenever `y'`, `t₁`, `t₂` are semisimple. -/
theorem isSS_centProd (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hy'ss : IsSS F ((y' : (d').ambientˣ) : (d').ambient))
    (ht₁ss : IsSS F (d.txU t₁ : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (d.txU t₂ : CliffordAlgebra d.QW)) :
    IsSS F (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient) := by
  have hcoe : (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient) =
      Φ ((y' : (d').ambientˣ) : (d').ambient) *
        (((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) : d.ambient) := by
    rw [centProd_apply, Subgroup.coe_mul, Units.val_mul]; rfl
  rw [hcoe]
  have htp_ss : IsSS F (((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) : d.ambient) :=
    isSS_prod ht₁ss (isSS_algHom j ht₂ss)
  exact isSS_mul_of_commute (d.commute_torusPairHom_fixAmb hx t₁ t₂ _).symm
    (isSS_algHom Φ hy'ss) htp_ss

/-- `lieTxTracelessPair` is closed under Jordan decomposition. -/
private theorem exists_jordan_lieTxTracelessPair (t₁ t₂ : ↥(d.torusOf x)) {Z : d.ambient}
    (hZ : Z ∈ d.lieTxTracelessPair x t₁ t₂) :
    ∃ s ∈ d.lieTxTracelessPair x t₁ t₂, ∃ n ∈ d.lieTxTracelessPair x t₁ t₂,
      IsSS F s ∧ IsNilpotent n ∧ Commute s n ∧ Z = s + n := by
  obtain ⟨hZ1, S₂, hS₂, hZ2⟩ := hZ
  obtain ⟨s₁, hs₁, n₁, hn₁, hss₁, hnil₁, hcsn₁, hZ1eq⟩ :=
    d.exists_jordan_lieTxTraceless_cent (x := x) _ hZ1
  obtain ⟨s₂, hs₂, n₂, hn₂, hss₂, hnil₂, hcsn₂, hS2eq⟩ :=
    d.exists_jordan_lieTxTraceless_cent (x := x) _ hS₂
  refine ⟨(s₁, j s₂), ⟨hs₁, s₂, hs₂, rfl⟩, (n₁, j n₂), ⟨hn₁, n₂, hn₂, rfl⟩,
    isSS_prod hss₁ (isSS_algHom j hss₂), isNilpotent_prod_iff.mpr ⟨hnil₁, hnil₂.map j⟩,
    Prod.ext hcsn₁.eq (hcsn₂.map j).eq, Prod.ext hZ1eq ?_⟩
  change Z.2 = j s₂ + j n₂
  rw [hZ2, hS2eq, map_add]

/-- Jordan semisimplicity passes to summands of the outer ideal sum. -/
theorem isSS_centProd_outer (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x)) :
    ∀ a ∈ d.lieMapFixAmb hx y', ∀ c ∈ d.lieTxTracelessPair x t₁ t₂,
      IsSS F (a + c) → IsSS F a ∧ IsSS F c := by
  have hdisj := d.disjoint_lieMapFixAmb_lieTxTracelessPair hx y' t₁ t₂
  have hcomm : ∀ a ∈ d.lieMapFixAmb hx y', ∀ c ∈ d.lieTxTracelessPair x t₁ t₂, Commute a c := by
    intro a ha c hc
    obtain ⟨Y', -, rfl⟩ := (d.mem_lieMapFixAmb hx y').mp ha
    obtain ⟨h1, S₂, hS₂, h2⟩ := hc
    rw [show c = (c.1, j S₂) from Prod.ext rfl h2]
    exact (d.commute_lieTx_fixAmb hx h1.1.1 hS₂.1.1 Y').symm
  exact fun _ ha _ hc hac => isSS_of_isSS_add_of_jordan hdisj hcomm
    (fun _ h => d.exists_jordan_map_fixAmb hx y' h)
    (fun _ h => d.exists_jordan_lieTxTracelessPair t₁ t₂ h) ha hc hac

/-- Jordan semisimplicity passes to summands of the inner ideal sum. -/
theorem isSS_centProd_inner (t₁ t₂ : ↥(d.torusOf x)) :
    ∀ a ∈ d.lieTxTracelessFst x t₁, ∀ c ∈ d.lieTxTracelessSnd x t₂,
      IsSS F (a + c) → IsSS F a ∧ IsSS F c := by
  intro a ha c hc hac
  obtain ⟨S₁, -, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp ha
  obtain ⟨S₂, -, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hc
  have h1a := isSS_algHom (AlgHom.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) hac
  have h2a := isSS_algHom (AlgHom.snd F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) hac
  exact ⟨isSS_prod (by simpa using h1a) (isSS_zero F),
    isSS_prod (isSS_zero F) (by simpa using h2a)⟩

/-- Adding a central scalar pair `(r₁, r₂)` preserves regular semisimplicity in `𝔤_y`. -/
theorem isRegularSS_add_scalar_iff (d₀ : GGPData F) (y : d₀.ambient) (r₁ r₂ : F) {Y : d₀.ambient}
    (hY : Y ∈ lieCentralizer d₀.lie y) :
    IsRegularSS (lieCentralizer d₀.lie y) (Y + (algebraMap F _ r₁, algebraMap F _ r₂)) ↔
      IsRegularSS (lieCentralizer d₀.lie y) Y := by
  have hs : IsSS F ((algebraMap F _ r₁, algebraMap F _ r₂) : d₀.ambient) :=
    isSS_prod (isSS_algebraMap r₁) (isSS_algebraMap r₂)
  exact isRegularSS_add_iff_of_central (𝔥 := lieCentralizer d₀.lie y) hs
    (fun W _ => Prod.ext (Algebra.commutes r₁ W.1).symm (Algebra.commutes r₂ W.2).symm) hY

/-- Spanning `𝔤_y = Φ(𝔤'_{y'}) + (𝔰_{x, t₁} × map j 𝔰_{x, t₂})`. -/
private theorem toSubmodule_lieCentralizer_centProd_eq_sup
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g) :
    (lieCentralizer d.lie
        (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)).toSubmodule =
      (d.lieMapFixAmb hx y').toSubmodule ⊔ (d.lieTxTracelessPair x t₁ t₂).toSubmodule := by
  refine le_antisymm ?_ (d.sup_le_toSubmodule_lieCentralizer_centProd hx y' t₁ t₂)
  intro X hX
  obtain ⟨hXl, hXy⟩ := mem_lieCentralizer.mp hX
  have hcx := d.commute_of_mem_lieCentralizer_of_grpCentralizer_le hcent hX
  obtain ⟨Y₀, hY₀, hCb, hCt⟩ := d.exists_lieCentralizer_centProd_sub hx y' t₁ t₂ hXl hcx hXy
  set C := X - Φ Y₀ with hCdef
  have hC_lie : C ∈ d.lie :=
    d.lie.sub_mem hXl ⟨map_mem_gspin_of_isNondeg _ (d').nondeg (mem_lieCentralizer.mp hY₀).1.1,
      map_mem_gspin_of_isNondeg _ (d').nondeg_QV (mem_lieCentralizer.mp hY₀).1.2⟩
  have hCx : (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) * C =
      C * (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) := by
    have hY₀x := (d.commute_fixAmb_of_fixedSub_le hx le_rfl Y₀).eq
    rw [hCdef, mul_sub, sub_mul, hcx, hY₀x]
  -- `C.1 ∈ 𝔱_{x, t₁}`
  have hC1 : C.1 ∈ d.txT t₁ := by
    refine mem_lieCentralizer.mpr ⟨mem_lieTx.mpr ⟨hC_lie.1, (congrArg Prod.fst hCx).symm,
      fun w hw => ?_⟩, (congrArg Prod.fst hCt.eq).symm⟩
    apply ι_injective d.QW
    rw [ι_adV hC_lie.1 w, map_zero, sub_eq_zero]
    obtain ⟨u, rfl⟩ := d.fixIsoW_surj x hw
    have h := congrArg Prod.fst (hCb (ι _ u, 0)).eq
    change C.1 * CliffordAlgebra.map (d.fixIsoW x) (ι _ u) =
      CliffordAlgebra.map (d.fixIsoW x) (ι _ u) * C.1 at h
    rw [CliffordAlgebra.map_apply_ι] at h
    exact h
  -- `C.2 = j Y₂ + r₂ · 1` with `Y₂ ∈ 𝔱_{x, t₂}` via `exists_snd_eq_map_inl_add`
  have h0C : ((0, C.2) : d.ambient) ∈ d.lie := ⟨zero_mem _, hC_lie.2⟩
  have h0Cb : ∀ b, Commute ((0, C.2) : d.ambient) (Φ b) := fun b =>
    Prod.ext (by simp) (by simpa [Prod.snd_mul] using congrArg Prod.snd (hCb b).eq)
  have h0Ct₂ : Commute ((0, C.2) : d.ambient)
      (((d.diag (t₂ : ↥(GSpin d.QW)) : ↥d.G) : d.ambientˣ) : d.ambient) :=
    Prod.ext (by simp) (by
      change C.2 * ((((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) : d.ambient)).2 =
        ((((d.torusPairHom (t₁, t₂) : ↥d.G) : d.ambientˣ) : d.ambient)).2 * C.2
      simpa [Prod.snd_mul] using congrArg Prod.snd hCt.eq)
  obtain ⟨Y₂, hY₂c, hY₂w, r₂, hC2eq⟩ := d.exists_snd_eq_map_inl_add hx hf₂ h0C h0Cb h0Ct₂
  have hY₂x : Y₂ * ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y₂ := by
    have hC2x := congrArg Prod.snd hCx
    change j ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * C.2 =
      C.2 * j ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) at hC2x
    rw [hC2eq, mul_add, add_mul, Algebra.commutes r₂, add_left_inj] at hC2x
    exact (d.inl_injective (by rw [map_mul, map_mul]; exact hC2x)).symm
  have hY₂ : Y₂ ∈ d.txT t₂ := by
    obtain ⟨hY₂g, hY₂t⟩ := mem_lieCentralizer.mp hY₂c
    refine mem_lieCentralizer.mpr ⟨mem_lieTx.mpr ⟨hY₂g, hY₂x, fun w hw => ?_⟩, hY₂t⟩
    apply ι_injective d.QW
    rw [ι_adV hY₂g w, map_zero]
    exact hY₂w w (hf₂.symm ▸ hw)
  -- Split `C.1 = r₁ · 1 + S₁` and `Y₂ = r₂' · 1 + S₂` and absorb scalars into `Y₀`
  obtain ⟨a₁, ha₁, S₁, hS₁, hC1eq⟩ := Submodule.mem_sup.mp
    ((d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent _).le hC1)
  obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp ha₁
  obtain ⟨a₂, ha₂, S₂, hS₂, hY₂eq⟩ := Submodule.mem_sup.mp
    ((d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent _).le hY₂)
  obtain ⟨r₂', rfl⟩ := Submodule.mem_span_singleton.mp ha₂
  refine Submodule.mem_sup.mpr ⟨Φ (Y₀ + (algebraMap F _ r₁, algebraMap F _ (r₂' + r₂))),
    (d.mem_lieMapFixAmb hx y').mpr
      ⟨_, add_mem hY₀ (scalar_mem_lieCentralizer (d') _ r₁ (r₂' + r₂)), rfl⟩,
    (S₁, j S₂), ⟨hS₁, S₂, hS₂, rfl⟩, ?_⟩
  rw [show X = Φ Y₀ + C by rw [hCdef]; abel, map_add, add_assoc]
  congr 1
  refine Prod.ext ?_ ?_
  · change CliffordAlgebra.map (d.fixIsoW x) (algebraMap F _ r₁) + S₁ = C.1
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, hC1eq]
  · change CliffordAlgebra.map (d.fixIsoV hx) (algebraMap F _ (r₂' + r₂)) + j S₂ = C.2
    rw [AlgHom.commutes, map_add, hC2eq, ← hY₂eq, map_add, map_smul, map_one,
      ← Algebra.algebraMap_eq_smul_one]
    abel

/-- **Outer ideal sum**: `𝔤_y = Φ(𝔤'_{y'}) ⊕ (𝔰_{x, t₁} × map j (𝔰_{x, t₂}))` as an `IsIdealSum`
under `G_y`. -/
theorem isIdealSum_centProd_outer
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x))
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (ht₁ss : IsSS F (d.txU t₁ : CliffordAlgebra d.QW))
    (ht₂ss : IsSS F (d.txU t₂ : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (y', (t₁, t₂)) = d.centProd hx (y', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g) :
    IsIdealSum (d.cpG hx y' t₁ t₂)
      (lieCentralizer d.lie (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient))
      (d.lieMapFixAmb hx y') (d.lieTxTracelessPair x t₁ t₂) := by
  -- Step 1: direct sum, commutativity, and nilpotent splitting via Jordan decomposition
  have hcomm_pair : ∀ a ∈ d.lieMapFixAmb hx y', ∀ c ∈ d.lieTxTracelessPair x t₁ t₂,
      Commute a c := by
    intro a ha c hc
    obtain ⟨Y', -, rfl⟩ := (d.mem_lieMapFixAmb hx y').mp ha
    obtain ⟨h1, S₂, hS₂, h2⟩ := hc
    rw [show c = (c.1, j S₂) from Prod.ext rfl h2]
    exact (d.commute_lieTx_fixAmb hx h1.1.1 hS₂.1.1 Y').symm
  have hdisj := d.disjoint_lieMapFixAmb_lieTxTracelessPair hx y' t₁ t₂
  have hsum := d.toSubmodule_lieCentralizer_centProd_eq_sup hx y' t₁ t₂ hf₂ hcent
  have hsplit := fun g hg =>
    d.exists_centProd_of_mem_grpCentralizer hx hxss y' t₁ t₂ hf₁ hf₂ ht₁ss ht₂ss hcent (g := g) hg
  -- Step 2: `G_y`-stability of each summand and independent conjugation via `centProd`
  refine ⟨hsum, hdisj, hcomm_pair,
    fun _ ha _ hc hac => isNilpotent_of_isNilpotent_add_of_jordan hdisj hcomm_pair
      (fun _ h => d.exists_jordan_map_fixAmb hx y' h)
      (fun _ h => d.exists_jordan_lieTxTracelessPair t₁ t₂ h) ha hc hac,
    fun g hg Y hY => ?_, fun g hg Z hZ => ?_, fun g₁ hg₁ g₂ hg₂ => ?_⟩
  · obtain ⟨a', s₁, s₂, rfl, ha', -, -⟩ := hsplit g hg
    obtain ⟨Y', hY', rfl⟩ := (d.mem_lieMapFixAmb hx y').mp hY
    change (((d.centProd hx (a', (s₁, s₂)) : ↥d.G) : d.ambientˣ) : d.ambient) * Φ Y' * _ ∈ _
    rw [d.centProd_conj_fixAmb hx a' s₁ s₂ Y']
    have ha'_mem : (a' : (d').ambientˣ) ∈ grpCentralizer (d').G (y' : (d').ambientˣ) :=
      Subgroup.mem_inf.mpr ⟨a'.property, Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val ha')⟩
    exact (d.mem_lieMapFixAmb hx y').mpr
      ⟨_, conj_mem_lieCentralizer (fun k hk W hW => (d').conj_mem_lie ⟨k, hk⟩ hW) ha'_mem hY', rfl⟩
  · obtain ⟨a', s₁, s₂, rfl, -, hs₁, hs₂⟩ := hsplit g hg
    obtain ⟨h1, S₂, hS₂, h2⟩ := hZ
    rw [show Z = (Z.1, j S₂) from Prod.ext rfl h2,
      d.centProd_conj_txPair hx a' s₁ s₂ h1.1.1 hS₂.1.1]
    exact ⟨d.conj_mem_txS t₁ _ (d.mem_txH_iff.mpr hs₁) _ h1,
      _, d.conj_mem_txS t₂ _ (d.mem_txH_iff.mpr hs₂) _ hS₂, rfl⟩
  · obtain ⟨a₁, s₁, s₂, rfl, ha₁, -, -⟩ := hsplit g₁ hg₁
    obtain ⟨a₂, u₁, u₂, rfl, -, hu₁, hu₂⟩ := hsplit g₂ hg₂
    refine ⟨((d.centProd hx (a₁, (u₁, u₂)) : ↥d.G) : d.ambientˣ), ?_,
      fun Y hY => ?_, fun Z hZ => ?_⟩
    · refine Subgroup.mem_inf.mpr ⟨Subtype.property _, Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val (?_ : d.centProd hx _ * d.centProd hx _ = _ * _))⟩
      rw [← map_mul, ← map_mul]
      exact congrArg (d.centProd hx) (Prod.ext ha₁ (Prod.ext hu₁ hu₂))
    · obtain ⟨Y', -, rfl⟩ := (d.mem_lieMapFixAmb hx y').mp hY
      change (((d.centProd hx (a₁, (u₁, u₂)) : ↥d.G) : d.ambientˣ) : d.ambient) * Φ Y' * _ =
        (((d.centProd hx (a₁, (s₁, s₂)) : ↥d.G) : d.ambientˣ) : d.ambient) * Φ Y' * _
      rw [d.centProd_conj_fixAmb hx a₁ u₁ u₂ Y', d.centProd_conj_fixAmb hx a₁ s₁ s₂ Y']
    · obtain ⟨h1, S₂, hS₂, h2⟩ := hZ
      rw [show Z = (Z.1, j S₂) from Prod.ext rfl h2,
        d.centProd_conj_txPair hx a₁ u₁ u₂ h1.1.1 hS₂.1.1,
        d.centProd_conj_txPair hx a₂ u₁ u₂ h1.1.1 hS₂.1.1]

/-- Outer orthogonality: `Φ(𝔤'_{y'}) ⊥ (𝔰_{x, t₁} × map j 𝔰_{x, t₂})` for `d.bilin`. -/
theorem bilin_orth_centProd_outer (y' : ↥(d').G) (t₁ t₂ : ↥(d.torusOf x)) :
    ∀ a ∈ d.lieMapFixAmb hx y', ∀ c ∈ d.lieTxTracelessPair x t₁ t₂,
      d.bilin a c = 0 ∧ d.bilin c a = 0 := by
  intro a ha c hc
  obtain ⟨Y', -, rfl⟩ := (d.mem_lieMapFixAmb hx y').mp ha
  obtain ⟨h1, S₂, hS₂, h2⟩ := hc
  have hcl : c ∈ d.lie :=
    ⟨(mem_lieTx.mp h1.1.1).1, h2 ▸ map_mem_gspin_of_isNondeg _ d.nondeg (mem_lieTx.mp hS₂.1.1).1⟩
  have hCb : ∀ b, Commute c (Φ b) := fun b => by
    rw [show c = (c.1, j S₂) from Prod.ext rfl h2]
    exact d.commute_lieTx_fixAmb hx h1.1.1 hS₂.1.1 b
  have hca : d.bilin c (Φ Y') = 0 := by
    rw [d.bilin_fixAmb_of_commute hx hcl hCb Y']
    have htr1 : scalarTrace d.QW c.1 = 0 := scalarTrace_eq_zero_of_mem_soSub h1.1.2
    have htr2 : scalarTrace d.QV c.2 = 0 := by
      rw [h2, scalarTrace_map]; exact scalarTrace_eq_zero_of_mem_soSub hS₂.1.2
    rw [htr1, htr2, map_zero]
    change 2 ^ (d.m - d.fixDim x) * (d').bilin 0 Y' = 0
    simp
  exact ⟨by rw [ggp_bilin_symm]; exact hca, hca⟩

/-- `IsGoodCentProd` yields the outer ideal sum. -/
theorem IsGoodCentProd.outer {d : GGPData F} {x : ↥(GSpin d.QW)}
    {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)} {y' : ↥(d.restrictFix x hx).G}
    {t₁ t₂ : ↥(d.torusOf x)} (h : d.IsGoodCentProd hx y' t₁ t₂) :
    IsIdealSum (d.cpG hx y' t₁ t₂)
      (lieCentralizer d.lie (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient))
      (d.lieMapFixAmb hx y') (d.lieTxTracelessPair x t₁ t₂) :=
  d.isIdealSum_centProd_outer hx h.xss y' t₁ t₂ h.fix₁ h.fix₂ h.ss₁ h.ss₂ h.cent

/-- `r · 1 + S` is regular semisimple in `𝔱_{x, t}` iff `S` is regular semisimple in `𝔰_{x, t}`. -/
theorem isRegularSS_txT_iff (t : ↥(d.torusOf x)) (r : F) {S : CliffordAlgebra d.QW}
    (hS : S ∈ d.txS t) :
    IsRegularSS (d.txT t) (r • (1 : CliffordAlgebra d.QW) + S) ↔ IsRegularSS (d.txS t) S :=
  isRegularSS_central_add_iff (d.lieTx_cent_eq_span_one_sup_lieTxTraceless_cent _)
    (fun _ => d.commute_of_mem_span_one) (fun _ => d.isSS_of_mem_span_one)
    (Submodule.smul_mem _ r (Submodule.subset_span rfl)) hS

/-- Regular semisimplicity of `E.e S` in `𝔪` matches that of `r · 1 + S` in `𝔱_{x, t}`. -/
theorem TxFactor.isRegularSS_iff {d : GGPData F} {x : ↥(GSpin d.QW)} {t : ↥(d.torusOf x)}
    {G : Subgroup d.ambientˣ} {𝔪 : LieSubalgebra F d.ambient} (E : d.TxFactor t G 𝔪)
    (r : F) {S : CliffordAlgebra d.QW} (hS : S ∈ d.txS t) :
    IsRegularSS 𝔪 (E.e S) ↔ IsRegularSS (d.txT t) (r • (1 : CliffordAlgebra d.QW) + S) :=
  (isRegularSS_map_nonUnital_iff E.e E.inj E.mem S).trans (d.isRegularSS_txT_iff t r hS).symm

/-- **Regular semisimplicity splits across all three factors** at `y = centProd (y', t₁, t₂)`:
for `Y' ∈ 𝔤'_{y'}`, `Z₁ ∈ 𝔱_{x, t₁}`, `Z₂ ∈ 𝔱_{x, t₂}`, the element `Φ Y' + (Z₁, map j Z₂)` is
regular semisimple in `𝔤_y` iff `Y'`, `Z₁`, `Z₂` are regular semisimple in `𝔤'_{y'}`, `𝔱_{x, t₁}`,
`𝔱_{x, t₂}`. -/
theorem isRegularSS_centProd_add_iff {d : GGPData F} {x : ↥(GSpin d.QW)}
    {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)} {y' : ↥(d.restrictFix x hx).G}
    {t₁ t₂ : ↥(d.torusOf x)} (h : d.IsGoodCentProd hx y' t₁ t₂)
    {Y' : (d.restrictFix x hx).ambient}
    (hY' : Y' ∈ lieCentralizer (d.restrictFix x hx).lie
      ((y' : (d.restrictFix x hx).ambientˣ) : (d.restrictFix x hx).ambient))
    {Z₁ Z₂ : CliffordAlgebra d.QW} (hZ₁ : Z₁ ∈ d.txT t₁) (hZ₂ : Z₂ ∈ d.txT t₂) :
    IsRegularSS (lieCentralizer d.lie
        (((d.centProd hx (y', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient))
        (((CliffordAlgebra.map (d.fixIsoW x)).prodMap (CliffordAlgebra.map (d.fixIsoV hx))) Y' +
          (Z₁, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) Z₂)) ↔
      IsRegularSS (lieCentralizer (d.restrictFix x hx).lie
          ((y' : (d.restrictFix x hx).ambientˣ) : (d.restrictFix x hx).ambient)) Y' ∧
      IsRegularSS (d.txT t₁) Z₁ ∧ IsRegularSS (d.txT t₂) Z₂ := by
  obtain ⟨r₁, r₂, S₁, hS₁, S₂, hS₂, rfl, rfl, hs⟩ := exists_scalar_split (hx := hx) hZ₁ hZ₂
  have h₁ := ((txFactorFst h).mem _).mpr ⟨S₁, hS₁, rfl⟩
  have h₂ := ((txFactorSnd h).mem _).mpr ⟨S₂, hS₂, rfl⟩
  rw [hs]
  refine (h.outer.isRegularSS_add_iff (d.isSS_centProd_outer hx y' t₁ t₂)
    ((d.mem_lieMapFixAmb hx y').mpr ⟨_, add_mem hY' (scalar_mem_lieCentralizer _ _ r₁ r₂), rfl⟩)
    (add_mem (h.inner.le₁ h₁) (h.inner.le₂ h₂))).trans (and_congr
      ((isRegularSS_map_iff _ (d.fixAmb_injective hx) _ _).trans
        (isRegularSS_add_scalar_iff _ _ _ _ hY')) ?_)
  exact (h.inner.isRegularSS_add_iff (d.isSS_centProd_inner t₁ t₂) h₁ h₂).trans
    (and_congr ((txFactorFst h).isRegularSS_iff r₁ hS₁) ((txFactorSnd h).isRegularSS_iff r₂ hS₂))

/-- **Group regularity transfers from the three factors to `G`**: if `g' ∈ G'_{x, reg}` and
`t₁, t₂ ∈ T_{x, reg}` with `W'_{tᵢ} = W'_x` and `G_y ⊆ G_x`, then `y = centProd (g', t₁, t₂)` is
regular semisimple in `G`. -/
theorem isRegularSS_centProd
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {g' : ↥(d').G} {t₁ t₂ : ↥(d.torusOf x)}
    (hf₁ : fixedSub (t₁ : ↥(GSpin d.QW)) = fixedSub x)
    (hf₂ : fixedSub (t₂ : ↥(GSpin d.QW)) = fixedSub x)
    (hcent : ∀ g : ↥d.G,
      g * d.centProd hx (g', (t₁, t₂)) = d.centProd hx (g', (t₁, t₂)) * g →
      g * d.diag x = d.diag x * g)
    (hg' : g' ∈ regularSet (d').G (d').lie)
    (ht₁ : d.txAmbEquiv x t₁ ∈ regularSet (d.txAmb x) (d.lieTx x))
    (ht₂ : d.txAmbEquiv x t₂ ∈ regularSet (d.txAmb x) (d.lieTx x)) :
    d.centProd hx (g', (t₁, t₂)) ∈ regularSet d.G d.lie := by
  have hyss := d.isSS_centProd hx g' t₁ t₂ hg'.1 ht₁.1 ht₂.1
  refine ⟨hyss, ?_⟩
  have hgood : d.IsGoodCentProd hx g' t₁ t₂ := ⟨hxss, hg'.1, hf₁, hf₂, ht₁.1, ht₂.1, hcent⟩
  have hreg0 : IsRegularSS (lieCentralizer d.lie
      (((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)) (0 : d.ambient) := by
    have h0eq : (0 : d.ambient) = Φ (0 : (d').ambient) + ((0 : CliffordAlgebra d.QW), j 0) := by
      simp [map_zero]; rfl
    rw [h0eq, isRegularSS_centProd_add_iff hgood (zero_mem _) (zero_mem _) (zero_mem _)]
    exact ⟨isRegularSS_zero_of_isLieAbelian hg'.2,
      isRegularSS_zero_of_isLieAbelian ht₁.2,
      isRegularSS_zero_of_isLieAbelian ht₂.2⟩
  have h2 := hreg0.2
  rwa [lieCentralizer_zero] at h2

end Ultrametric

end GGPData

end GSpinGGP
