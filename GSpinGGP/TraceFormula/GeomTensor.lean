/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DxTransport
import GSpinGGP.TraceFormula.MGeomLinear
import GSpinGGP.TraceFormula.TxChiKernel
import GSpinGGP.TraceFormula.TxGammaSum
import GSpinGGP.TraceFormula.TxWeylDisc

/-!
# The geometric side at `diag x` on finite sums of products

Let `x ∈ GSpin(W)(F)` be semisimple with `W'_x` nondegenerate, `T_x = torusOf x`, and
`(Ω', Ω'')` a small product good domain at `diag x`, so that `Ω_x = centProd(Ω' × Ω'' × Ω'')`.
Suppose that near `diag x` the quasi-character `θ` of `G(F)` is a finite sum of products,
`η_x^G(y)^{1/2} θ(y) = Σ_i θ'_i(g') a_i(t) b_i(t)` at `y = centProd(g', t, t)`.  Then
(`exists_nhds_mGeom_eq_sum_tensor`)

`m_geom(θ) = |C_x|⁻¹ Δ(x)^{-1/2} Σ_i m_geom(θ'_i) · Σ_S |W(T_x, S)|⁻¹ ∫_{S/F^×} D^{T_x} a_i b_i`,

`S` over the classes of elliptic maximal tori of `T_x`.  This is the last formula on p. 252 of
Beuzart-Plessis, Astérisque 418 (proof of Prop. 11.6.1).
-/

noncomputable section

open Filter MeasureTheory Topology
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]

/-- **`m_{geom,s}` of a finite linear combination** of elements of `QCfin d`, `s > 0` (Thesis
Prop 12.1.1(i): `m_{geom,s}` is a linear form).

Non-archimedean only through the binders of `mGeomS_add`; the real counterpart is the same
statement. -/
theorem mGeomS_finset_sum_smul (ψ : NontrivialAddChar F) {d : GGPData F} {ι : Type*}
    (I : Finset ι) (c : ι → ℂ) (θ : ι → ↥d.G → ℂ) (h : ∀ i ∈ I, θ i ∈ QCfin d) {s : ℝ}
    (hs : 0 < s) :
    mGeomS ψ d (∑ i ∈ I, c i • θ i) s = ∑ i ∈ I, c i * mGeomS ψ d (θ i) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mGeomS_zero]
  | insert i I hi ih =>
    have hI : ∀ j ∈ I, θ j ∈ QCfin d := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hi' := h i (Finset.mem_insert_self i I)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      mGeomS_add ψ d (Submodule.smul_mem _ _ hi')
        (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (hI j hj)) hs,
      mGeomS_smul ψ d _ hi' hs, ih hI]

namespace GGPData

variable {d : GGPData F} {x : ↥(GSpin d.QW)}

set_option hygiene false in
set_option quotPrecheck false in
/-- `D^{T_x}(t)` as a complex number. -/
local notation "Dₓ" t:max => ((weylDisc (d.lieTx x)
  ((d.txAmbEquiv x t : ↥(d.txAmb x)) : (CliffordAlgebra d.QW)ˣ) : ℝ) : ℂ)

omit [IsUltrametricDist F] in
/-- `D^{T_x}(s t s⁻¹) = D^{T_x}(t)`. -/
private theorem weylDisc_lieTx_conj (s t : ↥(d.torusOf x)) :
    weylDisc (d.lieTx x)
        ((d.txAmbEquiv x (s * t * s⁻¹) : ↥(d.txAmb x)) : (CliffordAlgebra d.QW)ˣ) =
      weylDisc (d.lieTx x) ((d.txAmbEquiv x t : ↥(d.txAmb x)) : (CliffordAlgebra d.QW)ˣ) := by
  rw [map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  refine weylDisc_units_conj (d.lieTx x) _ (le_antisymm ?_ fun X hX => ?_) _
  · rintro _ ⟨X, hX, rfl⟩
    exact conj_mem_lieTx s hX
  · refine ⟨conjAd F ((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)⁻¹ X,
      conj_mem_lieTx s⁻¹ hX, ?_⟩
    simp [mul_assoc]

/-- **Exchange of `Σ_i` with `Σ_S ∫`**: `Σ_S |W(T_x, S)|⁻¹ ∫ Σ_i m_i D^{T_x} a_i b_i` equals
`Σ_i m_i · txEllInt x (a_i) (b_i)` when each `txEllInt x (a_i) (b_i)` converges absolutely. -/
private theorem tsum_txExt_sum_eq {ι : Type} [Fintype ι] (m : ι → ℂ)
    {a b : ι → ↥(d.torusOf x) → ℂ} (h : ∀ i, d.TxEllIntegrable x (a i) (b i)) :
    letI : ∀ S : Subgroup ↥(GSpin d.QW), MeasurableSpace (d.TorusQuot S) := fun _ => borel _
    haveI : ∀ S : Subgroup ↥(GSpin d.QW), BorelSpace (d.TorusQuot S) := fun _ => ⟨rfl⟩
    ∑' c : d.TxEllTorusClass x, ((d.txWeylCardOf x (Quot.out c).val : ℂ))⁻¹ *
        ∫ q : d.TorusQuot (Quot.out c).val,
          d.txExt x (fun t => ∑ i, m i * (Dₓ t * a i t * b i t))
            (Quotient.out q : ↥(Quot.out c).val) ∂(probHaar _) =
      ∑ i, m i * d.txEllInt x (a i) (b i) := by
  let _ : ∀ S : Subgroup ↥(GSpin d.QW), MeasurableSpace (d.TorusQuot S) := fun _ => borel _
  have : ∀ S : Subgroup ↥(GSpin d.QW), BorelSpace (d.TorusQuot S) := fun _ => ⟨rfl⟩
  have hext : ∀ g, d.txExt x (fun t => ∑ i, m i * (Dₓ t * a i t * b i t)) g =
      ∑ i, m i * d.txExt x (fun t => Dₓ t * a i t * b i t) g := fun g => by
    classical
    by_cases hg : g ∈ d.torusOf x <;> simp [txExt, hg]
  have hint : ∀ c : d.TxEllTorusClass x, ((d.txWeylCardOf x (Quot.out c).val : ℂ))⁻¹ *
      ∫ q : d.TorusQuot (Quot.out c).val, d.txExt x (fun t => ∑ i, m i * (Dₓ t * a i t * b i t))
        (Quotient.out q : ↥(Quot.out c).val) ∂(probHaar _) =
      ∑ i, m i * (((d.txWeylCardOf x (Quot.out c).val : ℂ))⁻¹ *
        ∫ q : d.TorusQuot (Quot.out c).val, d.txExt x (fun t => Dₓ t * a i t * b i t)
          (Quotient.out q : ↥(Quot.out c).val) ∂(probHaar _)) := fun c => by
    simp only [hext]
    rw [integral_finsetSum _ fun i _ => ((h i).1 c).const_mul (m i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, mul_left_comm]
  have hsum : ∀ i, Summable fun c : d.TxEllTorusClass x =>
      ((d.txWeylCardOf x (Quot.out c).val : ℂ))⁻¹ *
        ∫ q : d.TorusQuot (Quot.out c).val, d.txExt x (fun t => Dₓ t * a i t * b i t)
          (Quotient.out q : ↥(Quot.out c).val) ∂(probHaar _) := fun i =>
    .of_norm ((h i).2.congr fun c => by rw [norm_mul, norm_inv, Complex.norm_natCast])
  rw [tsum_congr hint, Summable.tsum_finsetSum fun i _ => (hsum i).mul_left (m i)]
  exact Finset.sum_congr rfl fun i _ => tsum_mul_left

/-- **The integrand of the descent formula at `u ∈ F^× Ω''`, `u ∈ Γ(G,H)`**: on regular `g'` in
`A_{G'_x}(F) Ω'`, `D^G(diag u)^{1/2} θ(g' · diag u) = D^{T_x}(u) Σ_i a_i(u) b_i(u) θ'_i(g')`, so
`D^G(diag u)^{1/2} m_{geom,s}(1_{A Ω'} θ(· diag u))` is
`Σ_i m_{geom,s}(θ'_i) D^{T_x}(u) a_i(u) b_i(u)`.
Write `u = c t`, `t ∈ Ω''`: `g' · diag u = (c, c) · centProd(g', t, t)`, and `χ` is trivial on
`(c, c)`. -/
private theorem sqrt_mul_mGeomS_indicator_eq (ψ : NontrivialAddChar F)
    {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {hW' : ¬ IsHypPlane (d.restrictFix x hx).QW} {hV' : ¬ IsHypPlane (d.restrictFix x hx).QV}
    {ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (hfix : ∀ t ∈ Ω'', fixedSub (t : ↥(GSpin d.QW)) = fixedSub x)
    (hcent : ∀ g' ∈ ω', ∀ t ∈ Ω'', ∀ g : ↥d.G,
      g * d.centProd hx (g', (t, t)) = d.centProd hx (g', (t, t)) * g →
      g * d.diag x = d.diag x * g)
    (hη : ∀ g' ∈ ω', ∀ t ∈ Ω'',
      Real.sqrt (weylDisc d.lie ((d.diag (t : ↥(GSpin d.QW)) : ↥d.G) : d.ambientˣ)) =
        weylDisc (d.lieTx x) ((d.txAmbEquiv x t : ↥(d.txAmb x)) : (CliffordAlgebra d.QW)ˣ) *
          Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
            ((d.centProd hx (g', (t, t)) : ↥d.G) : d.ambientˣ)))
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ) {ι : Type} [Fintype ι]
    {θ' : ι → ↥(d.restrictFix x hx).G → ℂ} {a b : ι → ↥(d.torusOf x) → ℂ}
    (hθ' : ∀ i, θ' i ∈ QC (d.restrictFix x hx) (χ.restrictFix hx hW' hV') ∧
      ∀ g' ∉ ω', θ' i g' = 0)
    (ha : ∀ i, d.IsTxChiEquivariant x χ.chiW (a i))
    (hb : ∀ i, d.IsTxChiEquivariant x χ.chiV (b i))
    (htensor : ∀ g' ∈ regularSet (d.restrictFix x hx).G (d.restrictFix x hx).lie, g' ∈ ω' →
      ∀ t ∈ Ω'', t ∈ d.txEllRegSet x →
        (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
          ((d.centProd hx (g', (t, t)) : ↥d.G) : d.ambientˣ)) : ℂ) *
          θ (d.centProd hx (g', (t, t))) = ∑ i, θ' i g' * a i t * b i t)
    {u : ↥(d.torusOf x)} (hu : (u : ↥(GSpin d.QW)) ∈ d.txSat x Ω'') (huE : u ∈ d.txEllRegSet x)
    {s : ℝ} (hs : 0 < s) :
    (Real.sqrt (weylDisc d.lie ((d.diag (u : ↥(GSpin d.QW)) : ↥d.G) : d.ambientˣ)) : ℂ) *
        mGeomS ψ (d.restrictFix x hx)
          (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag (u : ↥(GSpin d.QW)))) s =
      ∑ i, mGeomS ψ (d.restrictFix x hx) (θ' i) s * (Dₓ u * a i u * b i u) := by
  classical
  obtain ⟨c, t, ht, hut⟩ := hu
  obtain rfl : u = d.txScalar x c * t := Subtype.ext hut
  have htE : t ∈ d.txEllRegSet x := (d.txScalar_mul_mem_txEllRegSet_iff x c t).1 huE
  -- everything is invariant under `t ↦ c t`
  have hD : weylDisc d.lie ((d.diag ((d.txScalar x c * t : ↥(d.torusOf x)) : ↥(GSpin d.QW)) :
      ↥d.G) : d.ambientˣ) = weylDisc d.lie ((d.diag (t : ↥(GSpin d.QW)) : ↥d.G) : d.ambientˣ) :=
    weylDisc_diag_scalar_mul d c t
  simp only [fun i => weylDisc_mul_mul_txScalar_invariant (ha i) (hb i) c t]
  rw [hD]
  set R := Real.sqrt (weylDisc d.lie ((d.diag (t : ↥(GSpin d.QW)) : ↥d.G) : d.ambientˣ)) with hR
  have hR0 : (R : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (weylDisc_pos d _)).ne'
  -- the function of `g'` is a linear combination of the `θ'_i` on the regular set
  have hEq : Set.EqOn
      (ω'.indicator fun g' => θ (d.fixEmbed hx g' *
        d.diag ((d.txScalar x c * t : ↥(d.torusOf x)) : ↥(GSpin d.QW))))
      (∑ i, ((R : ℂ)⁻¹ * (Dₓ t * a i t * b i t)) • θ' i)
      (regularSet (d.restrictFix x hx).G (d.restrictFix x hx).lie) := by
    intro g' hg'
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hω : g' ∈ ω'
    swap
    · rw [Set.indicator_of_notMem hω]
      exact (Finset.sum_eq_zero fun i _ => by rw [(hθ' i).2 g' hω, mul_zero]).symm
    rw [Set.indicator_of_mem hω]
    have hreg : d.centProd hx (g', (t, t)) ∈ regularSet d.G d.lie :=
      d.isRegularSS_centProd hx hxss (hfix t ht) (hfix t ht) (hcent g' hω t ht) hg'
        htE.1 htE.1
    have hmul : d.fixEmbed hx g' *
        d.diag ((d.txScalar x c * t : ↥(d.torusOf x)) : ↥(GSpin d.QW)) =
        d.scalarPair c c * d.centProd hx (g', (t, t)) := by
      rw [d.scalarPair_mul_centProd hx, centProd_apply]
      rfl
    have hχ : χ.toHom ⟨d.scalarPair c c, d.scalarPair_mem_AG c c⟩ = 1 :=
      χ.trivial_AGH _ ⟨c, d.diag_scalarGSpin c⟩
    have hθc := hθ.2 ⟨d.scalarPair c c, d.scalarPair_mem_AG c c⟩ _ hreg
    rw [hχ, inv_one, Circle.coe_one, one_mul] at hθc
    have hT := htensor g' hg' hω t ht htE
    rw [hmul, hθc, eq_comm]
    calc ∑ i, (R : ℂ)⁻¹ * (Dₓ t * a i t * b i t) * θ' i g'
        = (R : ℂ)⁻¹ * (Dₓ t * ∑ i, θ' i g' * a i t * b i t) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = (R : ℂ)⁻¹ * (R * θ (d.centProd hx (g', (t, t)))) := by
          rw [← hT, ← mul_assoc (Dₓ t), ← Complex.ofReal_mul, ← hη g' hω t ht]
      _ = θ (d.centProd hx (g', (t, t))) := inv_mul_cancel_left₀ hR0 _
  rw [mGeomS_congr_regularSet ψ _ hEq, mGeomS_finset_sum_smul ψ _ _ _
    (fun i _ => mem_QCfin_of_mem_QC _ (hθ' i).1) hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, mul_inv_cancel_left₀ hR0, mul_comm]

/-- **The geometric side on finite sums of products** (Beuzart-Plessis, Astérisque 418, proof of
Prop. 11.6.1, p. 252, last display: `m_{geom,x}(θ_f) = m_geom(θ_{f'_x}) ∫_{Γ_ani(H''_x)} …`, here
for a finite sum; Thesis Prop. 12.3.1).  Let `x` be semisimple with `W'_x` nondegenerate and
`(Ω', Ω'')` a small product good domain at `diag x`.  Let `θ ∈ QC(G, χ)` vanish on the regular
elements off `A_G(F) Ω_x^G`, and suppose
`η_x^G(y)^{1/2} θ(y) = Σ_i θ'_i(g') a_i(t) b_i(t)` at `y = centProd(g', t, t)`
for `g' ∈ A_{G'_x}(F) Ω'` regular and `t ∈ Ω''` elliptic regular in `T_x`, where
`θ'_i ∈ QC(G'_x, χ')` is supported in `A_{G'_x}(F) Ω'`, and `a_i`, `b_i` are conjugation-invariant
functions on `T_x(F)`, equivariant for `χ_W`, `χ_V`, with `a_i` supported in `F^× Ω''`, `a_i b_i`
in the elliptic regular set, and `txEllInt x (a_i) (b_i)` absolutely convergent.  Then
`m_geom(θ) = |C_x|⁻¹ Δ(x)^{-1/2} Σ_i m_geom(θ'_i) · txEllInt x (a_i) (b_i)`.

Proof.  For `s > 0`, `IsGeomDescentDomain.mGeomS_descent` writes `m_{geom,s}(θ)` as a sum over
classes of `Γ`-tori of `T_x`; the integrand is `D^{T_x} Σ_i m_{geom,s}(θ'_i) a_i b_i`
(`sqrt_mul_mGeomS_indicator_eq`), so `tsum_txGammaClass_eq_tsum_txEllTorusClass` turns the sum into
`Σ_i m_{geom,s}(θ'_i) txEllInt x (a_i) (b_i)`.  Let `s → 0⁺`.

Non-archimedean: `Ω'`, `Ω''` are open and closed.  Real counterpart: the same formula on completely
invariant open sets with smooth cutoffs, finite sums being replaced by limits (density of tensors
and continuity of `m_geom`). -/
theorem exists_nhds_mGeom_eq_sum_tensor (ψ : NontrivialAddChar F)
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hW : ¬ IsHypPlane d.QW) (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW)
    (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV) :
    ∃ M ∈ 𝓝 (d.diag x), ∃ M' ∈ 𝓝 (1 : ↥(d.restrictFix x hx).G),
      ∃ M'' ∈ 𝓝 (⟨x, d.self_mem_torusOf x⟩ : ↥(d.torusOf x)),
      ∀ {C : Subgroup Fˣ} {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)},
        d.IsDiagProductDomain hx M M' M'' Ω' Ω'' → d.IsDiagSignDomain hx Ω' Ω'' →
        d.IsDiagScalarDomain hx C Ω' Ω'' →
        (∀ g' ∈ Ω', (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g') ∈ Ω') →
        ∀ {χ : CentralCharOn d} {θ : ↥d.G → ℂ}, θ ∈ QC d χ →
        (∀ g ∈ regularSet d.G d.lie,
          g ∉ (d.AG : Set ↥d.G) * d.conjSat (d.centProdSet hx Ω' Ω'') → θ g = 0) →
        ∀ {ι : Type} [Fintype ι] (θ' : ι → ↥(d.restrictFix x hx).G → ℂ)
          (a b : ι → ↥(d.torusOf x) → ℂ),
        (∀ i, θ' i ∈ QC (d.restrictFix x hx) (χ.restrictFix hx hW' hV') ∧
          ∀ g' ∉ ((d.restrictFix x hx).AG : Set _) * Ω', θ' i g' = 0) →
        (∀ i, d.IsTxChiEquivariant x χ.chiW (a i) ∧ d.IsTxChiEquivariant x χ.chiV (b i)) →
        (∀ i (t : ↥(d.torusOf x)), (t : ↥(GSpin d.QW)) ∉ d.txSat x Ω'' → a i t = 0) →
        (∀ i (t : ↥(d.torusOf x)), t ∉ d.txEllRegSet x → a i t * b i t = 0) →
        (∀ i s t, a i (s * t * s⁻¹) = a i t ∧ b i (s * t * s⁻¹) = b i t) →
        (∀ i, d.TxEllIntegrable x (a i) (b i)) →
        (∀ g' ∈ regularSet (d.restrictFix x hx).G (d.restrictFix x hx).lie,
          g' ∈ ((d.restrictFix x hx).AG : Set _) * Ω' → ∀ t ∈ Ω'', t ∈ d.txEllRegSet x →
            (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
              ((d.centProd hx (g', (t, t)) : ↥d.G) : d.ambientˣ)) : ℂ) *
              θ (d.centProd hx (g', (t, t))) = ∑ i, θ' i g' * a i t * b i t) →
        mGeom ψ d θ = (Nat.card (d.pmQuot x) : ℂ)⁻¹ * (Real.sqrt (deltaGGP d x) : ℂ)⁻¹ *
          ∑ i, mGeom ψ (d.restrictFix x hx) (θ' i) * d.txEllInt x (a i) (b i) := by
  classical
  -- Step 1: the neighbourhoods
  obtain ⟨M', hM', M₁'', hM₁'', hgeom⟩ := d.exists_nhds_isGeomDescentDomain_sat hx hxss hW
  obtain ⟨M₂, hM₂, M₂'', hM₂'', hcent⟩ :=
    d.exists_nhds_isDiagProductDomain_hcent_fixedSub hx hxss hW' hV'
  obtain ⟨M₃, hM₃, hsqrt⟩ := sqrt_weylDisc_diag_eq hx hxss hW' hV'
  refine ⟨M₂ ∩ M₃, inter_mem hM₂ hM₃, M', hM', M₁'' ∩ M₂'', inter_mem hM₁'' hM₂'', ?_⟩
  intro C Ω' Ω'' hP hS hC hdiag χ θ hθ hθ0 ι _ θ' a b hθ' hab haU habE habc hint htensor
  have hG := hgeom (hP.mono subset_rfl subset_rfl Set.inter_subset_left) hS hC hdiag
  have hc := hcent _ _ _ (hP.mono Set.inter_subset_left subset_rfl Set.inter_subset_right)
  have hη := hsqrt (hP.mono Set.inter_subset_right subset_rfl subset_rfl)
  -- Step 2: the formula for `m_{geom,s}`, `s > 0`
  have hformula : ∀ s : ℝ, 0 < s → mGeomS ψ d θ s =
      (Nat.card (d.pmQuot x) : ℂ)⁻¹ * ((deltaGGP d x ^ (s - 1 / 2) : ℝ) : ℂ) *
        ∑ i, mGeomS ψ (d.restrictFix x hx) (θ' i) s * d.txEllInt x (a i) (b i) := by
    intro s hs
    let _ : ∀ S : Subgroup ↥(GSpin d.QW), MeasurableSpace (d.TorusQuot S) := fun _ => borel _
    have : ∀ S : Subgroup ↥(GSpin d.QW), BorelSpace (d.TorusQuot S) := fun _ => ⟨rfl⟩
    rw [hG.mGeomS_descent ψ hxss hθ hθ0 hs, ← tsum_txExt_sum_eq _ hint]
    have hne : ∀ t : ↥(d.torusOf x), ∑ i, mGeomS ψ (d.restrictFix x hx) (θ' i) s *
        (Dₓ t * a i t * b i t) ≠ 0 → ∃ i, a i t * b i t ≠ 0 := fun t ht => by
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
      exact ⟨i, right_ne_zero_of_mul (mul_assoc (Dₓ t) _ _ ▸ right_ne_zero_of_mul hi)⟩
    rw [← tsum_txGammaClass_eq_tsum_txEllTorusClass (U := d.txSat x Ω'')
      (fun u hu huT => (hG.fix u hu huT).1) (fun u hu huT _ hg => hG.commute_of_commute hu huT hg)
      (fun c t => Finset.sum_congr rfl fun i _ => by
        rw [weylDisc_mul_mul_txScalar_invariant (hab i).1 (hab i).2 c t])
      (fun r t => Finset.sum_congr rfl fun i _ => by
        rw [weylDisc_lieTx_conj, (habc i r t).1, (habc i r t).2])
      (fun t ht => by
        obtain ⟨i, hi⟩ := hne t ht
        exact not_imp_comm.1 (haU i t) (left_ne_zero_of_mul hi))
      (fun t ht => by
        obtain ⟨i, hi⟩ := hne t ht
        exact not_imp_comm.1 (habE i t) hi)]
    -- compare the integrands at each class of `Γ`-tori
    refine congrArg _ (tsum_congr fun cl => congrArg _ (integral_congr_ae (.of_forall fun q => ?_)))
    have hqT : ((Quotient.out q : ↥(Quot.out cl).val) : ↥(GSpin d.QW)) ∈ d.torusOf x :=
      (Quot.out cl).property.1 (Quotient.out q : ↥(Quot.out cl).val).2
    dsimp only
    split_ifs with hq
    · have huE := (hG.isGammaElt_iff_mem_txEllRegSet (u := ⟨_, hqT⟩) hq.1).1 hq.2.1
      exact (sqrt_mul_mGeomS_indicator_eq ψ hxss hc.1
        (fun g' hg' t ht => (hc.2 g' hg' t ht t ht).1) hη hθ hθ' (fun i => (hab i).1)
        (fun i => (hab i).2) htensor (u := ⟨_, hqT⟩) hq.1 huE hs).trans
        (txExt_of_mem (fun t => ∑ i, mGeomS ψ (d.restrictFix x hx) (θ' i) s *
          (Dₓ t * a i t * b i t)) ⟨_, hqT⟩).symm
    · exact zero_mul _
  -- Step 3: `s → 0⁺`
  have hΔ := deltaGGP_pos d x hxss
  have hpow : Tendsto (fun s : ℝ => ((deltaGGP d x ^ (s - 1 / 2) : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (Real.sqrt (deltaGGP d x) : ℂ)⁻¹) := by
    have h : ContinuousAt (fun s : ℝ => deltaGGP d x ^ (s - 1 / 2)) 0 :=
      (Real.continuousAt_const_rpow hΔ.ne').comp (continuousAt_id.sub continuousAt_const)
    have h0 : deltaGGP d x ^ ((0 : ℝ) - 1 / 2) = (Real.sqrt (deltaGGP d x))⁻¹ := by
      rw [zero_sub, Real.rpow_neg hΔ.le, Real.sqrt_eq_rpow]
    rw [← Complex.ofReal_inv, ← h0]
    exact (Complex.continuous_ofReal.continuousAt.comp h).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (tendsto_mGeomS_mGeom ψ d (mem_QCfin_of_mem_QC d hθ)) ?_
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun s hs => (hformula s hs).symm) ?_
  exact (tendsto_const_nhds.mul hpow).mul (tendsto_finsetSum _ fun i _ =>
    (tendsto_mGeomS_mGeom ψ _ (mem_QCfin_of_mem_QC _ (hθ' i).1)).mul_const _)

end GGPData

end GSpinGGP
