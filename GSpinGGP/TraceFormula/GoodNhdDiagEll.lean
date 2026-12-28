/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DistribJLift
import GSpinGGP.TraceFormula.GeomDescentDomain
import GSpinGGP.TraceFormula.GeomTensor
import GSpinGGP.TraceFormula.TxChiLift
import GSpinGGP.TraceFormula.TxTensorSplit

/-!
# Good neighbourhoods at elliptic diagonal points

The geometric expansion near `diag x`, `x ∈ GSpin(W)(F)` semisimple and elliptic with `x̄ ≠ 1`
(Thesis Prop 12.3.1; Beuzart-Plessis, Astérisque 418, Prop. 11.6.1, pp. 250–252).

* `exists_nhds_exists_lift_distribJ_eq_mGeom`: the expansion for `P_χ f̃`, `f̃` a lift to `G(F)`
  of a product `f' ⊗ f₁ ⊗ f₂` on `G_x(F) = G'_x(F) · (T_x(F) × T_x(F))`, under (HYP).
* `exists_good_nhd_of_diag_ell`: the expansion on an invariant clopen neighbourhood of `diag x`,
  reduced to these lifts by splitting `θ_f` near `diag x` into products.
-/

noncomputable section

open MeasureTheory Topology Filter
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

open GGPData

/-! ### From the splitting on `𝔱_x` to tensors of characters -/

section Tensor

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]

/-- **The splitting in terms of characters** (Beuzart-Plessis, Astérisque 418, proof of
Prop. 11.6.1, p. 251).  Let `η_x^G(y)^{1/2} θ(y) = ∑_i θ'_i(g') b_i(Y₁) c_i(Y₂)` at
`y = centProd (g', x e^{Y₁}, x e^{Y₂})`, `Y₁, Y₂ ∈ ω''`, with elliptic regular entries
(`exists_tensor_split_ell`), and let `θ'_i`, `b_i`, `c_i` be the characters of `f'_i`, `f_{1,i}`,
`f_{2,i}` there.  Then `η_x^G(z)^{1/2} θ(z) = ∑_i (θ_{f'_i} ⊗ θ_{f_{1,i}} ⊗ θ_{f_{2,i}})(z)` on
`Ω_x ∩ G_ell,reg(F)`.

Non-archimedean (a finite sum, on the domain `Ω'' = x exp(ω'')`).  Real counterpart: a limit of such
finite sums in the completed tensor product (Beuzart-Plessis, Prop. 4.4.1(v)). -/
private theorem sqrt_descentJac_mul_eq_sum_thetaTensor_of_split
    {d : GGPData F} {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW)
    (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)
    {ω₀ : Set (CliffordAlgebra d.QW)} {C : Subgroup Fˣ}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    {ω'' : Set (CliffordAlgebra d.QW)} {U_C : Set F}
    (hE : d.IsTxExpDomain x ω₀ C Ω'' ω'' U_C)
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} {ι : Type*} [Fintype ι]
    {θ' : ι → ↥(d.restrictFix x hx).G → ℂ} {b c : ι → ↥(d.lieTx x) → ℂ}
    (hsplit : ∀ (g' : ↥(d.restrictFix x hx).G) (Y₁ Y₂ : ↥(d.lieTx x))
      (t₁ t₂ : ↥(d.torusOf x)),
      g' ∈ (d.restrictFix x hx).ellRegSet →
      g' ∈ ((d.restrictFix x hx).AG : Set ↥(d.restrictFix x hx).G) * Ω' →
      (Y₁ : CliffordAlgebra d.QW) ∈ ω'' → (Y₂ : CliffordAlgebra d.QW) ∈ ω'' →
      d.IsTxExp x t₁ Y₁ → d.IsTxExp x t₂ Y₂ →
      t₁ ∈ d.txEllRegSet x → t₂ ∈ d.txEllRegSet x →
      (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
          ((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ)) : ℂ) *
        θ (d.centProd hx (g', (t₁, t₂))) = ∑ i, θ' i g' * b i Y₁ * c i Y₂)
    {f' : ι → ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ι → ↥(d.torusOf x) → ℂ}
    (hf' : ∀ i, IsChiEquivariant (d.restrictFix x hx) (χ.restrictFix hx hW' hV') (f' i))
    (h₁ : ∀ i, d.IsTxChiEquivariant x χ.chiW (f₁ i))
    (h₂ : ∀ i, d.IsTxChiEquivariant x χ.chiV (f₂ i))
    (hθ' : ∀ i, ∀ g' ∈ (d.restrictFix x hx).ellRegSet,
      thetaF (d.restrictFix x hx) (f' i) g' = θ' i g')
    (hb : ∀ i (Y : ↥(d.lieTx x)) (t : ↥(d.torusOf x)), (Y : CliffordAlgebra d.QW) ∈ ω'' →
      d.IsTxExp x t Y → t ∈ d.txEllRegSet x → d.txThetaEll x (f₁ i) t = b i Y)
    (hc : ∀ i (Y : ↥(d.lieTx x)) (t : ↥(d.torusOf x)), (Y : CliffordAlgebra d.QW) ∈ ω'' →
      d.IsTxExp x t Y → t ∈ d.txEllRegSet x → d.txThetaEll x (f₂ i) t = c i Y) :
    ∀ z ∈ d.centProdSet hx Ω' Ω'', z ∈ d.ellRegSet →
      (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (z : d.ambientˣ)) : ℂ) * θ z =
        ∑ i, d.thetaTensor hx (f' i) (f₁ i) (f₂ i) z := by
  rintro _ ⟨⟨g', t₁, t₂⟩, ⟨hg', ht₁, ht₂⟩, rfl⟩ hz
  obtain ⟨hg'e, ht₁e, ht₂e⟩ := d.mem_ellRegSet_of_centProd_mem_ellRegSet hx hW hV hxss hz
  obtain ⟨Y₁, hY₁, hYt₁⟩ := hE.exists_exp t₁ ht₁
  obtain ⟨Y₂, hY₂, hYt₂⟩ := hE.exists_exp t₂ ht₂
  rw [hsplit g' ⟨Y₁, hE.subset_lieTx hY₁⟩ ⟨Y₂, hE.subset_lieTx hY₂⟩ t₁ t₂ hg'e
    ⟨1, one_mem _, g', hg', one_mul g'⟩ hY₁ hY₂ hYt₁ hYt₂ ht₁e ht₂e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [thetaTensor_centProd (hf' i) (h₁ i) (h₂ i), hθ' i g' hg'e,
    hb i ⟨Y₁, hE.subset_lieTx hY₁⟩ t₁ hY₁ hYt₁ ht₁e,
    hc i ⟨Y₂, hE.subset_lieTx hY₂⟩ t₂ hY₂ hYt₂ ht₂e]

end Tensor

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (ψ : NontrivialAddChar F) (d : GGPData F)

/-! ### The geometric expansion for the lift of a tensor -/

/-- **The geometric expansion for the lift of a tensor** (Beuzart-Plessis, Astérisque 418, proof of
Prop. 11.6.1, (11.6.2) and the last display of p. 252; Thesis, proof of Prop. 12.3.1).  Assume
(HYP), and let `x ∈ GSpin(W)(F)` be semisimple with `x̄ ≠ 1` and `diag x` in the closure of
`G(F)_{ell,reg}`.  For a small product good domain `Ω_x` at `diag x` and strongly cuspidal `f'`,
`f₁`, `f₂` with central characters `χ|_{A_{G'_x}(F)}`,
`χ_W`, `χ_V`, supported in `A_{G'_x}(F) Ω'`, `F^× Ω''`, `F^× Ω''`, there is a strongly cuspidal
`f̃ ∈ C_c^∞(G(F))` supported in `Ω_x^G`, with `η^{1/2} θ_{f̃} = θ_{f'} ⊗ θ_{f₁} ⊗ θ_{f₂}` on `Ω_x`,
and `J(P_χ f̃) = m_geom(θ_{P_χ f̃})`.

Proof.  Both sides are `|C_x|⁻¹ vol(C × C) Δ(x)^{-1/2}` times a sum over `w ∈ D_x`.  The term of `w`
is `J^{G'_x}(f'_w) J^A(f_{1,w}, f_{2,w})` for `J` (`exists_lift_distribJ_chiProj`), and
`m_geom(θ_{f'_w}) txEllInt(θ_{f_{1,w}}, θ_{f_{2,w}})` for `m_geom`
(`exists_nhds_mGeom_eq_sum_tensor`).  The first factors agree by (HYP), since
`dim G'_x < dim G`, and the second by the local trace formula of `T_x` (`txKernelChi_spec`).

Non-archimedean by nature (compact open `C`, `P_χ` of a function cut by `1_{Ω_x}`).  Real
counterpart: the same identity for a lift cut by a smooth function on `A_G(F)`. -/
theorem exists_nhds_exists_lift_distribJ_eq_mGeom (h : HYP ψ d) (hW : ¬ IsHypPlane d.QW)
    {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hx1 : specP d.QW x ≠ 1) (hell : d.diag x ∈ closure d.ellRegSet)
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV) :
    ∃ M ∈ 𝓝 (d.diag x), ∃ M' ∈ 𝓝 (1 : ↥(d.restrictFix x hx).G),
      ∃ M'' ∈ 𝓝 (⟨x, d.self_mem_torusOf x⟩ : ↥(d.torusOf x)),
      ∀ {C : Subgroup Fˣ} {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)},
        d.IsDiagProductDomain hx M M' M'' Ω' Ω'' → d.IsDiagSignDomain hx Ω' Ω'' →
        d.IsDiagScalarDomain hx C Ω' Ω'' →
        (∀ g' ∈ Ω', (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g') ∈ Ω') →
        ∀ (χ : CentralCharOn d) {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ},
        f' ∈ ScuspTestFn (d.restrictFix x hx) (χ.restrictFix hx hW' hV') →
        f₁ ∈ d.TxScuspTestFn x χ.chiW → f₂ ∈ d.TxScuspTestFn x χ.chiV →
        (∀ g', f' g' ≠ 0 → g' ∈ ((d.restrictFix x hx).AG : Set ↥(d.restrictFix x hx).G) * Ω') →
        (∀ t, f₁ t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'') →
        (∀ t, f₂ t ≠ 0 → (t : ↥(GSpin d.QW)) ∈ d.txSat x Ω'') →
        ∃ ft ∈ testFunctions ↥d.G, IsStronglyCuspidal d ft ∧
          (∀ g, ft g ≠ 0 → g ∈ d.conjSat (d.centProdSet hx Ω' Ω'')) ∧
          (∀ p : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)),
            d.centProd hx p ∈ d.centProdSet hx Ω' Ω'' →
            d.centProd hx p ∈ regularSet d.G d.lie → d.IsReadPoint hx (d.centProd hx p) →
              (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
                ((d.centProd hx p : ↥d.G) : d.ambientˣ)) : ℂ) * thetaF d ft (d.centProd hx p) =
                thetaF (d.restrictFix x hx) f' p.1 * d.txThetaEll x f₁ p.2.1 *
                  d.txThetaEll x f₂ p.2.2) ∧
          distribJ d ψ (chiProj d χ ft) = mGeom ψ d (thetaF d (chiProj d χ ft)) := by
  have hV := d.not_isHypPlane_QV_of_restrictFix hx hV'
  have hellT := d.txEllRegSet_nonempty_of_mem_closure hV hxss hell
  -- Step 1: the neighbourhoods
  obtain ⟨M'₁, hM'₁, M''₁, hM''₁, hA⟩ := d.exists_nhds_isGeomDescentDomain_sat hx hxss hW
  obtain ⟨M₂, hM₂, M'₂, hM'₂, M''₂, hM''₂, hgeom⟩ :=
    exists_nhds_mGeom_eq_sum_tensor ψ hx hxss hW hW' hV'
  obtain ⟨M₃, hM₃, M''₃, hM''₃, hcent⟩ :=
    d.exists_nhds_isDiagProductDomain_hcent_fixedSub hx hxss hW' hV'
  refine ⟨M₂ ∩ M₃, inter_mem hM₂ hM₃, M'₁ ∩ M'₂, inter_mem hM'₁ hM'₂,
    M''₁ ∩ (M''₂ ∩ M''₃), inter_mem hM''₁ (inter_mem hM''₂ hM''₃), ?_⟩
  intro C Ω' Ω'' hp hs hc hdiag χ f' f₁ f₂ hf' h₁ h₂ hs' hs₁ hs₂
  have hG := hA (hp.mono subset_rfl Set.inter_subset_left Set.inter_subset_left) hs hc hdiag
  obtain ⟨hfix, hcent⟩ := hcent _ _ _ (hp.mono Set.inter_subset_right subset_rfl
    (Set.inter_subset_right.trans Set.inter_subset_right))
  -- Step 2: the lift and the value of `J`
  obtain ⟨ft, hft, hsc, hfts, hθ, hJ⟩ := exists_lift_distribJ_chiProj hxss hell hW hW' hV' hp hs hc
    hdiag χ ψ hf' h₁ h₂ hs' hs₁ hs₂ fun t ht => (hG.fix t ht t.2).2
  refine ⟨ft, hft, hsc, hfts, hθ, ?_⟩
  -- Step 3: the twisted factors `f'_w`, `f_{1,w}`, `f_{2,w}`
  let v : ↥(d.dxReps x) → ↥(d.centralizerModAG (d.diag x)) := fun w =>
    ⟨w, d.mem_centralizerModAG_of_mem_dxReps x w.2⟩⁻¹
  let φ' : ↥(d.dxReps x) → ↥(d.restrictFix x hx).G → ℂ := fun w => f' ∘ d.fixConj hx (v w)
  let φ₁ : ↥(d.dxReps x) → ↥(d.torusOf x) → ℂ := fun w =>
    f₁ ∘ d.txConj ⟨d.fst (v w : ↥d.G), d.fst_mem_pmNormalizer_of_mem_centralizerModAG x (v w)⟩
  let φ₂ : ↥(d.dxReps x) → ↥(d.torusOf x) → ℂ := fun w =>
    f₂ ∘ d.txConjV x hxss (d.snd_conj_incl_eq x (v w))
  have hφ' : ∀ w, φ' w ∈ ScuspTestFn (d.restrictFix x hx) (χ.restrictFix hx hW' hV') := fun w =>
    d.comp_fixConj_mem_scuspTestFn hx hW' hV' (v w) hf'
  have hφ₁ : ∀ w, φ₁ w ∈ d.TxScuspTestFn x χ.chiW := fun w =>
    d.comp_txConj_mem_txScuspTestFn x _ h₁
  have hφ₂ : ∀ w, φ₂ w ∈ d.TxScuspTestFn x χ.chiV := fun w =>
    d.comp_txConjV_mem_txScuspTestFn x hxss _ h₂
  have hsφ' : ∀ w, ∀ g' ∉ ((d.restrictFix x hx).AG : Set _) * Ω',
      thetaF (d.restrictFix x hx) (φ' w) g' = 0 := fun w g' hg' =>
    thetaF_eq_zero_of_support_subset_invariant (d.restrictFix x hx)
      (d.isInvariantClopen_AG_mul_left hx hp).2.2.1
      (mem_AG_mul_of_comp_fixConj_ne_zero hW' hV' hs hs' (v w)) hg'
  have hker := fun w => txKernelChi_spec hxss hellT hp hc (hφ₁ w) (hφ₂ w)
    (mem_txSat_of_comp_txConjV_ne_zero hxss hs hs₂ (d.snd_conj_incl_eq x (v w)))
  -- Step 4: the character of `P_χ f̃` vanishes off `A_G(F) Ω_x^G`
  have hP := chiProj_mem_scusp d χ hft hsc.inline
  have hθ0 : ∀ g ∈ regularSet d.G d.lie,
      g ∉ (d.AG : Set ↥d.G) * d.conjSat (d.centProdSet hx Ω' Ω'') →
      thetaF d (chiProj d χ ft) g = 0 := fun g _ hg =>
    thetaF_eq_zero_of_support_subset_invariant d hp.isInvariantClopen.2.2.1
      (support_chiProj_subset hfts) hg
  -- Step 5: the geometric side
  have hM := hgeom (hp.mono Set.inter_subset_left Set.inter_subset_right
      (Set.inter_subset_right.trans Set.inter_subset_left)) hs hc hdiag (thetaF_mem_QC d χ hP) hθ0
    (fun w => (d.agVol C : ℂ) • thetaF (d.restrictFix x hx) (φ' w))
    (fun w => d.txThetaEll x (φ₁ w)) (fun w => d.txThetaEll x (φ₂ w))
    (fun w => ⟨Submodule.smul_mem _ _ (thetaF_mem_QC _ _ (hφ' w)), fun g' hg' => by
      rw [Pi.smul_apply, hsφ' w g' hg', smul_zero]⟩)
    (fun w => ⟨txThetaEll_txScalar_mul (hφ₁ w).2.1, txThetaEll_txScalar_mul (hφ₂ w).2.1⟩)
    (fun w t ht => by_contra fun hne => ht (mem_txSat_of_txThetaEll_ne_zero hp.conj_mem_right
      (mem_txSat_of_comp_txConj_ne_zero hs hs₁ _) hne))
    (fun w s t => ⟨txThetaEll_conj _ s t, txThetaEll_conj _ s t⟩)
    (fun w => (hker w).2.1)
    (fun g' hg' hg'Ω t ht hte => by
      have hy : d.centProd hx (g', (t, t)) ∈
          (d.AG : Set ↥d.G) * d.centProdSet hx Ω' Ω'' := by
        obtain ⟨a, ha, g₀, hg₀, rfl⟩ := hg'Ω
        obtain ⟨c₁, c₂, rfl⟩ := (d.restrictFix x hx).exists_eq_scalarPair_of_mem_AG hW' hV' ha
        refine ⟨d.scalarPair c₁ c₂, d.scalarPair_mem_AG c₁ c₂, _,
          ⟨(g₀, (t, t)), ⟨hg₀, ht, ht⟩, rfl⟩, ?_⟩
        rw [centProd_apply, centProd_apply, map_mul, d.fixEmbed_scalarPair, mul_assoc]
      rw [sqrt_descentJac_mul_thetaF_chiProj hW hV hxss hW' hV' hp hs hc χ hf'.2.1 h₁.2.1 h₂.2.1
        hft hsc hfts hθ hy (d.isRegularSS_centProd hx hxss (hfix t ht) (hfix t ht)
          (hcent g' hg'Ω t ht t ht).1 hg' hte.1 hte.1) ⟨(g', (t, t)), rfl, hg', hte, hte⟩,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [thetaTensor_inv_conj_centProd hxss hf' h₁.2.1 h₂.2.1
        ⟨w, d.mem_centralizerModAG_of_mem_dxReps x w.2⟩ (g', (t, t))]
      simp only [Pi.smul_apply, smul_eq_mul, φ', φ₁, φ₂, v, mul_assoc])
  -- Step 6: compare term by term, with (HYP) for `G'_x`
  have hterm : ∀ w, mGeom ψ (d.restrictFix x hx)
        ((d.agVol C : ℂ) • thetaF (d.restrictFix x hx) (φ' w)) *
        d.txEllInt x (d.txThetaEll x (φ₁ w)) (d.txThetaEll x (φ₂ w)) =
      (d.agVol C : ℂ) * (distribJ (d.restrictFix x hx) ψ (φ' w) *
        ∫ q, d.txKernelChi x (φ₁ w) (φ₂ w) q ∂(d.txQuotMeasure x)) := fun w => by
    rw [mGeom_smul ψ _ _ (mem_QCfin_of_mem_QC _ (thetaF_mem_QC _ _ (hφ' w))), (hker w).2.2,
      (h _ (d.dimG_restrictFix_lt hx hx1)).1 _ _ (hφ' w), mul_assoc]
  rw [hJ, hM, Finset.sum_congr rfl fun w _ => hterm w, ← Finset.mul_sum]
  ring

/-! ### The good neighbourhood -/

variable (χ : CentralCharOn d)

/-- **`J` and `m_geom` agree on an average of functions on which they agree.** -/
private theorem distribJ_smul_sum_eq_mGeom {ι : Type*} (s : Finset ι) (m : ℂ)
    {f : ι → ↥d.G → ℂ} (hf : ∀ i ∈ s, f i ∈ ScuspTestFn d χ)
    (hJ : ∀ i ∈ s, distribJ d ψ (f i) = mGeom ψ d (thetaF d (f i))) :
    distribJ d ψ (m • ∑ i ∈ s, f i) = mGeom ψ d (thetaF d (m • ∑ i ∈ s, f i)) := by
  have hfin : ∀ i ∈ s, thetaF d (f i) ∈ QCfin d := fun i hi =>
    mem_QCfin_of_mem_QC d (thetaF_mem_QC d χ (hf i hi))
  have hθ : Set.EqOn (thetaF d (m • ∑ i ∈ s, f i)) (m • ∑ i ∈ s, thetaF d (f i))
      (regularSet d.G d.lie) := fun g hg => by
    rw [thetaF_const_smul, (sum_mem_scuspTestFn_and_thetaF_sum d χ s hf).2 hg, Pi.smul_apply,
      smul_eq_mul]
  rw [GGPData.distribJ_smul, distribJ_finsetSum d χ ψ s hf, mGeom_congr_regularSet ψ d hθ,
    mGeom_smul ψ d m (Submodule.sum_mem _ hfin), mGeom_finset_sum_of_mem ψ d s _ hfin,
    Finset.sum_congr rfl hJ]

/-- **Thesis Prop 12.3.1, the elliptic diagonal case** (BP Prop 11.6.1).  Assume (HYP).  Let
`x ∈ GSpin(W)(F)` be semisimple with `x̄ = P(x) ≠ 1` and `diag x` in the closure of
`G(F)_{ell,reg}`, with `W`, `V` and the descended spaces `W'_x`, `V'_x` (`restrictFix`) not
hyperbolic planes.  Then `diag x` has an invariant clopen neighbourhood `Ω` on which the geometric
expansion holds.  (The other points away from `A_G(F)` are reduced to this case in
`exists_good_nhd_of_not_nearCentral`, `TraceFormula/GoodNhdAwayH.lean`; the hypotheses on
`W'_x`, `V'_x` follow from the others, `not_isHypPlane_restrictFix_of_mem_closure_ellRegSet`.)

Proof.  `G_x = G'_x · (T_x × T_x)`, with `G'_x` the group of the smaller triple `restrictFix x` and
`T_x = torusOf x`.  Take `Ω = A_G(F) Ω_x^{G(F)}` for a small product good domain `Ω_x` at `diag x`,
and let `f` be supported in `Ω`.  On the elliptic set of `Ω_x`, `η^{1/2} θ_f` is a finite sum of
products `θ'_i ⊗ b_i ⊗ c_i` (`exists_tensor_split_ell`), and `θ'_i`, `b_i`, `c_i` are the characters
of strongly cuspidal functions on `G'_x(F)` and `T_x(F)` (`exists_scusp_eqOn_ell`,
`exists_nhds_txLift_chi`).  The products lift to functions `f̃_i` on `G(F)` with
`J(P_χ f̃_i) = m_geom(θ_{P_χ f̃_i})` (`exists_nhds_exists_lift_distribJ_eq_mGeom`; here (HYP) for
`G'_x` is used), and a multiple `f_0` of `∑_i P_χ f̃_i` has `θ_{f_0} = θ_f` on `G_ell,reg(F)`
(`thetaF_average_eqOn_ellRegSet`).  Under (HYP), `J(f) - m_geom(θ_f)` depends only on `θ_f` on that
set (`distribJ_sub_mGeom_eq_of_eqOn_ell`), so it is `J(f_0) - m_geom(θ_{f_0}) = 0`. -/
theorem exists_good_nhd_of_diag_ell (h : HYP ψ d) (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) {x : ↥(GSpin d.QW)}
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hx1 : specP d.QW x ≠ 1) (hell : d.diag x ∈ closure d.ellRegSet)
    (hW' : ¬ IsHypPlane (d.restrictFix x (isNondeg_fixedSub_of_isSS d.nondeg x hxss)).QW)
    (hV' : ¬ IsHypPlane (d.restrictFix x (isNondeg_fixedSub_of_isSS d.nondeg x hxss)).QV) :
    ∃ Ω, IsInvariantClopen d Ω ∧ d.diag x ∈ Ω ∧ IsGeomGood ψ d χ Ω := by
  have hx := isNondeg_fixedSub_of_isSS d.nondeg x hxss
  -- Step 1: the neighbourhoods, which depend only on `x` and `ψ`, and one domain inside them
  obtain ⟨M₁, hM₁, M', hM', M''₁, hM''₁, hJ⟩ :=
    exists_nhds_exists_lift_distribJ_eq_mGeom ψ d h hW hx hxss hx1 hell hW' hV'
  obtain ⟨M₂, hM₂, M''₂, hM''₂, ω₂, hω₂, hsplit⟩ := d.exists_tensor_split_ell hx hxss hW' hV'
  obtain ⟨ω₃, hω₃, ωt, hωt, hωt_inv, hlift⟩ := d.exists_nhds_txLift_chi hx hxss
    (d.txEllRegSet_nonempty_of_mem_closure hV hxss hell)
  obtain ⟨C, Ω', Ω'', ω'', U_C, hp, hs, hc, hdiag, hE, -, hω''⟩ :=
    d.exists_isDiagProductDomain_isTxExpDomain hx hxss (inter_mem hM₁ hM₂) hM'
      (inter_mem hM''₁ hM''₂) (inter_mem hω₂ hω₃) hωt hωt_inv
  refine ⟨(d.AG : Set ↥d.G) * d.conjSat (d.centProdSet hx Ω' Ω''), hp.isInvariantClopen,
    ⟨1, d.AG.one_mem, d.diag x, ⟨1, d.diag x, hp.diag_mem, by simp⟩, one_mul _⟩,
    fun f hf hsupp => ?_⟩
  -- Step 2: split `η^{1/2} θ_f` on the elliptic set of `Ω_x`
  obtain ⟨n, θ', b, c, hθ', hqc, h0, hC, hsum⟩ := hsplit
    (hp.mono Set.inter_subset_right subset_rfl Set.inter_subset_right) hc
    (hE.mono Set.inter_subset_left) (thetaF_mem_QC d χ hf)
  -- Step 3: `θ'_i` is the character of a function on `G'_x(F)` supported in `A_{G'_x}(F) Ω'`
  have hinv := d.isInvariantClopen_AG_mul_left hx hp
  choose f₀ hf₀ hθ₀ using fun i => exists_scusp_eqOn_ell (d.restrictFix x hx)
    (χ.restrictFix hx hW' hV') (hθ' i).1
  have hf' := fun i => indicator_mem_scuspTestFn (d.restrictFix x hx)
    (χ.restrictFix hx hW' hV') (hf₀ i) hinv
  have hθf' : ∀ i, ∀ g' ∈ (d.restrictFix x hx).ellRegSet, thetaF (d.restrictFix x hx)
      ((((d.restrictFix x hx).AG : Set _) * Ω').indicator (f₀ i)) g' = θ' i g' := by
    intro i g' hg'
    rw [thetaF_indicator_of_invariant _ hinv.2.2.1]
    by_cases hmem : g' ∈ ((d.restrictFix x hx).AG : Set _) * Ω'
    · rw [Set.indicator_of_mem hmem, hθ₀ i hg']
    · rw [Set.indicator_of_notMem hmem, (hθ' i).2 g' hmem]
  -- Step 4: `b_i` and `c_i` are characters of functions on `T_x(F)` supported in `F^× Ω''`
  have hE₃ := hE.mono Set.inter_subset_right
  choose f₁ hf₁ hsf₁ hb using fun i => hlift hp hc hE₃ hω'' χ.chiW χ.continuous_chiW (b i)
    (fun ψ' => (hqc i ψ').1) (fun Y hY => (h0 i Y hY).1)
    (fun r hr c₀ hcr Y hYr => (hC i r hr c₀ hcr Y hYr).1)
  choose f₂ hf₂ hsf₂ hc' using fun i => hlift hp hc hE₃ hω'' χ.chiV χ.continuous_chiV (c i)
    (fun ψ' => (hqc i ψ').2) (fun Y hY => (h0 i Y hY).2)
    (fun r hr c₀ hcr Y hYr => (hC i r hr c₀ hcr Y hYr).2)
  -- Step 5: lift the products to `G(F)`; an average of the lifts has the character `θ_f` on
  -- `G_ell,reg(F)`
  choose ft hft hsc hfts hθt hJt using fun i =>
    hJ (hp.mono Set.inter_subset_left subset_rfl Set.inter_subset_left) hs hc hdiag χ
      (hf' i) (hf₁ i) (hf₂ i) (fun _ => Set.mem_of_indicator_ne_zero) (hsf₁ i) (hsf₂ i)
  obtain ⟨hf_avg, hθ_avg⟩ := thetaF_average_eqOn_ellRegSet hW hV hxss hW' hV' hp hs hc χ hf
    (fun _ hg => hsupp hg) (fun i => (hf' i).2.1) (fun i => (hf₁ i).2.1) (fun i => (hf₂ i).2.1)
    (sqrt_descentJac_mul_eq_sum_thetaTensor_of_split hx hW hV hxss hW' hV' hE hsum
      (fun i => (hf' i).2.1) (fun i => (hf₁ i).2.1) (fun i => (hf₂ i).2.1) hθf' hb hc')
    hft hsc hfts hθt
  -- Step 6: compare `f` with the average
  have hdiff := distribJ_sub_mGeom_eq_of_eqOn_ell ψ d χ h hf hf_avg hθ_avg.symm
  rwa [distribJ_smul_sum_eq_mGeom ψ d χ Finset.univ _
    (fun i _ => chiProj_mem_scusp d χ (hft i) (hsc i).inline) (fun i _ => hJt i), sub_self,
    sub_eq_zero] at hdiff

end GSpinGGP
