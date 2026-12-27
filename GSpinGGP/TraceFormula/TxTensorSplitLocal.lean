/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.EvaluationSpan
import GSpinGGP.TraceFormula.RegularSetAG
import GSpinGGP.TraceFormula.TxLocalChart

/-!
# Splitting a quasi-character into products near a point of `Ω_x`

Let `x ∈ GSpin(W)(F)` be semisimple with `W'_x` nondegenerate, `d' = d.restrictFix x hx`,
`θ ∈ QC d χ`, and let `Ω_x = Ω' × (Ω'' × Ω'')` be a small product good domain at `diag x`.  The
function `θ_x = (η_x^G)^{1/2} θ` on `G_x(F)`, evaluated at `centProd (g', t₁, t₂)`
(`descendCentProd`), is, near any point of `Ω_x`, a finite sum of products of functions of `g'`, of `t₁` and of `t₂`
(Beuzart-Plessis, Astérisque 418, Prop. 4.4.1(v), pp. 91–92, printed for `F = ℝ`, and proof of
Prop. 11.6.1, p. 250).

* `descendCentProd`: the function `θ_x` in the coordinates of `centProd`.
* `descendCentProd_mul_conj`: its behaviour under `A_G(F)` and conjugation.
* `exists_local_tensor_split_centProd`: the splitting near a point `(k', k₁, k₂)`, with factors that
  are linear combinations of coordinate slices of `θ_x`.

Near a semisimple `(h', s₁, s₂)` the local expansion of `θ` at `y₀ = centProd (h', s₁, s₂)` and the
product formula `jHat_centProd_product` give a finite sum of products of functions of `Y'`, `Z₁`,
`Z₂` at `(h' e^{Y'}, s₁ e^{Z₁}, s₂ e^{Z₂})`; every point of a suitable invariant neighbourhood is of
this form up to conjugation and scalars, separately in each variable.  Linear algebra
(`exists_trilinear_eval_basis_of_mem_span`) replaces the factors by slices.  An arbitrary point is
reached from its semisimple part, which lies in the closure of its conjugacy class.
-/

noncomputable section

open CliffordAlgebra Filter Topology
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

section Descend

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- **The descent `θ_x = (η_x^G)^{1/2} θ` of `θ` to `G_x(F)`** (Beuzart-Plessis, Astérisque 418,
§3.2, p. 63), in the coordinates `(g', t₁, t₂)` of `centProd : G'_x × T_x × T_x → G_x`.

Unified: it makes sense over any local field. -/
def descendCentProd (θ : ↥d.G → ℂ) (g' : ↥(d.restrictFix x hx).G) (t₁ t₂ : ↥(d.torusOf x)) : ℂ :=
  (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
      ((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ)) : ℂ) *
    θ (d.centProd hx (g', (t₁, t₂)))

end Descend

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

local notation "d'" => d.restrictFix x hx

set_option quotPrecheck false in
local notation "Φ" =>
  (CliffordAlgebra.map (GGPData.fixIsoW _ x)).prodMap (CliffordAlgebra.map (GGPData.fixIsoV _ hx))

local notation "j" => CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)

/-! ## 1. Equivariance of the descended function -/

/-- Multiplying `g'` by `(a₁, a₂)`, `t₁` by `c₁` and `t₂` by `c₂`, and conjugating the three
variables, multiplies `θ_x` by `χ_W(a₁ c₁)⁻¹ χ_V(a₂ c₂)⁻¹` at regular points. -/
theorem descendCentProd_mul_conj
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ) (a₁ a₂ c₁ c₂ : Fˣ)
    (k' g' : ↥(d').G) (k₁ k₂ t₁ t₂ : ↥(d.torusOf x))
    (hreg : d.centProd hx ((d').scalarPair a₁ a₂ * (k' * g' * k'⁻¹),
      (d.txScalar x c₁ * (k₁ * t₁ * k₁⁻¹), d.txScalar x c₂ * (k₂ * t₂ * k₂⁻¹))) ∈
        regularSet d.G d.lie) :
    d.centProd hx (g', (t₁, t₂)) ∈ regularSet d.G d.lie ∧
      d.descendCentProd hx θ ((d').scalarPair a₁ a₂ * (k' * g' * k'⁻¹))
          (d.txScalar x c₁ * (k₁ * t₁ * k₁⁻¹)) (d.txScalar x c₂ * (k₂ * t₂ * k₂⁻¹)) =
        ((((χ.chiW a₁ * χ.chiV a₂)⁻¹ : Circle) : ℂ) * (((χ.chiW c₁)⁻¹ : Circle) : ℂ) *
          (((χ.chiV c₂)⁻¹ : Circle) : ℂ)) * d.descendCentProd hx θ g' t₁ t₂ := by
  obtain ⟨ψ⟩ := nonempty_nontrivialAddChar (F := F)
  set q := d.centProd hx (k', (k₁, k₂))
  set y := d.centProd hx (g', (t₁, t₂))
  have hκ := isSliceWeight_sqrt_descentJac (hx := hx) hxss
  have e : d.centProd hx ((d').scalarPair a₁ a₂ * (k' * g' * k'⁻¹),
      (d.txScalar x c₁ * (k₁ * t₁ * k₁⁻¹), d.txScalar x c₂ * (k₂ * t₂ * k₂⁻¹))) =
      d.scalarPair (a₁ * c₁) (a₂ * c₂) * (q * y * q⁻¹) := by
    have h1 : q * y * q⁻¹ = d.centProd hx (k' * g' * k'⁻¹, (k₁ * t₁ * k₁⁻¹, k₂ * t₂ * k₂⁻¹)) := by
      rw [← map_inv, ← map_mul, ← map_mul]; rfl
    rw [h1, ← d.scalarPair_mul_scalarPair, mul_assoc (d.scalarPair a₁ a₂),
      d.scalarPair_mul_centProd hx, centProd_apply,
      centProd_apply, map_mul, d.fixEmbed_scalarPair hx, mul_assoc]
  have hA : ∀ u v : Fˣ, d.scalarPair u v ∈ d.AG := d.scalarPair_mem_AG
  rw [e] at hreg
  have hqy : q * y * q⁻¹ ∈ regularSet d.G d.lie := by
    have h := mul_mem_regularSet_of_mem_AG d (⟨_, hA (a₁ * c₁) (a₂ * c₂)⟩ : ↥d.AG)⁻¹ hreg
    rwa [Subgroup.coe_inv, inv_mul_cancel_left] at h
  have hy : y ∈ regularSet d.G d.lie := by
    have h := conj_mem_regularSet d q⁻¹ _ hqy
    rwa [show q⁻¹ * (q * y * q⁻¹) * q⁻¹⁻¹ = y by group] at h
  refine ⟨hy, ?_⟩
  unfold descendCentProd
  have h1 := hκ.central (a₁ * c₁) (a₂ * c₂) (q * y * q⁻¹)
  have h2 := hκ.conj (k', (k₁, k₂)) y
  have h3 := hθ.2 ⟨_, hA (a₁ * c₁) (a₂ * c₂)⟩ _ hqy
  dsimp only at h1 h2 h3
  rw [e, h1, h2, h3, (hθ.1 ψ).1 q y hy]
  have h4 : χ.toHom ⟨_, hA (a₁ * c₁) (a₂ * c₂)⟩ =
      χ.chiW a₁ * χ.chiV a₂ * χ.chiW c₁ * χ.chiV c₂ := by
    change χ.toHom (d.scalarPairHom (a₁ * c₁, a₂ * c₂)) = χ.toHom (d.scalarPairHom (a₁, 1)) *
      χ.toHom (d.scalarPairHom (1, a₂)) * χ.toHom (d.scalarPairHom (c₁, 1)) *
        χ.toHom (d.scalarPairHom (1, c₂))
    simp only [← map_mul, Prod.mk_mul_mk, one_mul, mul_one]
  rw [h4]
  simp only [mul_inv, Circle.coe_mul]
  ring

/-! ## 2. The expansion near a semisimple point -/

/-- **The product expansion of `θ_x` at a semisimple `(h', s₁, s₂)`**: for `Y'`, `Z₁`, `Z₂` near `0`
in `𝔤'_{h'}`, `𝔱_{x, s₁}`, `𝔱_{x, s₂}`, the value of `θ_x` at a regular
`(h' e^{Y'}, s₁ e^{Z₁}, s₂ e^{Z₂})` is a finite sum of products of functions of `Y'`, `Z₁`, `Z₂`.
At `y₀ = centProd (h', s₁, s₂)` the point is `y₀ e^X`, `X = Φ Y' + (Z₁, j Z₂)`; use the local
expansion of `θ` at `y₀`, `jHat_centProd_product`, and that `η_x^G` is constant near `y₀`. -/
private theorem exists_nhds_descendCentProd_eq_sum (ψ : NontrivialAddChar F) {θ : ↥d.G → ℂ}
    (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ) {h' : ↥(d').G} {s₁ s₂ : ↥(d.torusOf x)}
    (hgood : d.IsGoodCentProd hx h' s₁ s₂)
    (hη : descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
      ((d.centProd hx (h', (s₁, s₂)) : ↥d.G) : d.ambientˣ) ≠ 0) :
    ∃ ω' ∈ 𝓝 (0 : (d').ambient), ∃ ω₁ ∈ 𝓝 (0 : CliffordAlgebra d.QW),
      ∃ ω₂ ∈ 𝓝 (0 : CliffordAlgebra d.QW), ∃ (κ : Type) (_ : Fintype κ)
        (φ' : κ → (d').ambient → ℂ) (φ₁ φ₂ : κ → CliffordAlgebra d.QW → ℂ),
        ∀ (Y' : (d').ambient) (Z₁ Z₂ : CliffordAlgebra d.QW) (z' : ↥(d').G)
          (z₁ z₂ : ↥(d.torusOf x)),
          Y' ∈ ω' → Y' ∈ lieCentralizer (d').lie ((h' : (d').ambientˣ) : (d').ambient) →
          ((z' : (d').ambientˣ) : (d').ambient) = expA F Y' →
          Z₁ ∈ ω₁ → Z₁ ∈ d.txT s₁ → (d.txU z₁ : CliffordAlgebra d.QW) = expA F Z₁ →
          Z₂ ∈ ω₂ → Z₂ ∈ d.txT s₂ → (d.txU z₂ : CliffordAlgebra d.QW) = expA F Z₂ →
          d.centProd hx (h' * z', (s₁ * z₁, s₂ * z₂)) ∈ regularSet d.G d.lie →
          d.descendCentProd hx θ (h' * z') (s₁ * z₁) (s₂ * z₂) =
            ∑ i, φ' i Y' * φ₁ i Z₁ * φ₂ i Z₂ := by
  set y₀ : ↥d.G := d.centProd hx (h', (s₁, s₂)) with hy₀
  have hyss : IsSS F ((y₀ : d.ambientˣ) : d.ambient) :=
    d.isSS_centProd hx h' s₁ s₂ hgood.yss hgood.ss₁ hgood.ss₂
  have := isTopologicalRing_of_moduleTopology F d.ambient
  obtain ⟨c, hcfin, ω₀, hω₀, hexp⟩ := hθ.2 _ hyss
  obtain ⟨ωr, hωr, hreg⟩ := d.exists_nhds_isRegularSS_lieCentralizer_of_mul_expA _ hyss
  obtain ⟨Ua, hUa, hadd⟩ := expA_add_of_commute F (A := d.ambient)
  -- a neighbourhood of `y₀` in `G` on which `η_x^G` is constant along `G_x`
  have hmem : ∀ q, d.centProd hx q ∈ Subgroup.centralizer {d.diag x} := fun q => by
    rw [← d.range_centProd hx hgood.xss]; exact ⟨q, rfl⟩
  obtain ⟨V, hV, hVη⟩ := mem_nhds_subtype _ _ _ |>.1 (eventually_descentJac_eq_of_ne_zero d.lie
    (fun g hg X hX => d.conj_mem_lie ⟨g, hg⟩ hX) (y := ⟨y₀, hmem _⟩) hη)
  -- the linear map `(Y', Z₁, Z₂) ↦ Φ Y' + (Z₁, j Z₂)`
  let P : (CliffordAlgebra d.QW × CliffordAlgebra d.QW) →ₐ[F] d.ambient :=
    (AlgHom.id F (CliffordAlgebra d.QW)).prodMap j
  have hPinj : Function.Injective P := Function.Injective.prodMap Function.injective_id
    d.inl_injective
  have hΦc : Continuous (Φ) := IsModuleTopology.continuous_of_linearMap (Φ).toLinearMap
  have hPc : Continuous P := IsModuleTopology.continuous_of_linearMap P.toLinearMap
  have hf : Tendsto (fun q : (d').ambient × (CliffordAlgebra d.QW × CliffordAlgebra d.QW) =>
      Φ q.1) (𝓝 0) (𝓝 0) :=
    (hΦc.comp _root_.continuous_fst).tendsto' _ _ (map_zero (Φ))
  have hs : Tendsto (fun q : (d').ambient × (CliffordAlgebra d.QW × CliffordAlgebra d.QW) =>
      P q.2) (𝓝 0) (𝓝 0) :=
    (hPc.comp _root_.continuous_snd).tendsto' _ _ (map_zero P)
  have hX : Tendsto (fun q : (d').ambient × (CliffordAlgebra d.QW × CliffordAlgebra d.QW) =>
      Φ q.1 + P q.2) (𝓝 0) (𝓝 0) := by simpa using hf.add hs
  have hpair : ∀ᶠ q in 𝓝 (0 : (d').ambient × (CliffordAlgebra d.QW × CliffordAlgebra d.QW)),
      expA F q.2 = (expA F q.2.1, expA F q.2.2) :=
    (_root_.continuous_snd.tendsto' _ 0 rfl).eventually
      (p := fun Z => expA F Z = (expA F Z.1, expA F Z.2))
      (((eventually_map_expA (F := F) (LinearMap.fst F (CliffordAlgebra d.QW)
        (CliffordAlgebra d.QW)) (fun X n => Prod.pow_fst X n)).and
      (eventually_map_expA (F := F) (LinearMap.snd F (CliffordAlgebra d.QW)
        (CliffordAlgebra d.QW)) (fun X n => Prod.pow_snd X n))).mono
        fun Z hZ => Prod.ext hZ.1 hZ.2)
  have hev := (((hX.eventually hω₀).and (hX.eventually hωr)).and
    ((hf.eventually hUa).and (hs.eventually hUa))).and
      (hpair.and (hX.eventually (eventually_mul_expA_mem F hV)))
  obtain ⟨ω', hω', ω₁₂, hω₁₂, hω⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨ω₁, hω₁, ω₂, hω₂, hω''⟩ := mem_nhds_prod_iff.1 hω₁₂
  let E := nilOrbitCentProd hgood
  refine ⟨ω', hω', ω₁, hω₁, ω₂, hω₂, ↥hcfin.toFinset, inferInstance,
    fun O Y' => (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
        (y₀ : d.ambientˣ)) : ℂ) * c O *
      jHat (grpCentralizer (d').G (h' : (d').ambientˣ))
        (lieCentralizer (d').lie ((h' : (d').ambientˣ) : (d').ambient)) (d').bilin ψ
        (E.symm O).1 Y',
    fun O => jHat (d.txH s₁) (d.txT s₁) (cliffTraceBilin d.QW) ψ (E.symm O).2.1,
    fun O => jHat (d.txH s₂) (d.txT s₂) (cliffTraceBilin d.QW) ψ (E.symm O).2.2,
    fun Y' Z₁ Z₂ z' z₁ z₂ hY'ω hY' hz' hZ₁ω hZ₁ hz₁ hZ₂ω hZ₂ hz₂ hyreg => ?_⟩
  obtain ⟨⟨⟨hXω, hXr⟩, hΦa, hPa⟩, hP2, hXV⟩ :=
    hω (Set.mk_mem_prod hY'ω (hω'' (Set.mk_mem_prod hZ₁ω hZ₂ω)))
  dsimp only at hXω hXr hΦa hPa hP2 hXV
  have hPZ : P (Z₁, Z₂) = (Z₁, j Z₂) := rfl
  -- the exponential
  have hcomm : ∀ b, Commute (P (Z₁, Z₂)) (Φ b) :=
    d.commute_lieTx_fixAmb hx (mem_lieCentralizer.mp hZ₁).1 (mem_lieCentralizer.mp hZ₂).1
  have hval : (((d.centProd hx (h' * z', (s₁ * z₁, s₂ * z₂)) : ↥d.G) : d.ambientˣ) : d.ambient) =
      ((y₀ : d.ambientˣ) : d.ambient) * expA F (Φ Y' + P (Z₁, Z₂)) := by
    have h1 : d.centProd hx (h' * z', (s₁ * z₁, s₂ * z₂)) =
        y₀ * (d.fixEmbed hx z' * d.torusPairHom (z₁, z₂)) := by
      rw [show (h' * z', (s₁ * z₁, s₂ * z₂)) = (h', (s₁, s₂)) * (z', (z₁, z₂)) from rfl, map_mul]
      rfl
    have h2 : (((d.torusPairHom (z₁, z₂) : ↥d.G) : d.ambientˣ) : d.ambient) =
        P ((d.txU z₁ : CliffordAlgebra d.QW), (d.txU z₂ : CliffordAlgebra d.QW)) := rfl
    rw [h1, hadd _ hΦa _ hPa (hcomm Y').symm, Subgroup.coe_mul, Units.val_mul, Subgroup.coe_mul,
      Units.val_mul, h2, hz₁, hz₂, ← hP2, map_expA_of_algHom_injective P hPinj,
      ← map_expA_of_algHom_injective (Φ) (d.fixAmb_injective hx), ← hz']
    rfl
  -- regularity of the three components
  have hX𝔤 : Φ Y' + P (Z₁, Z₂) ∈ lieCentralizer d.lie ((y₀ : d.ambientˣ) : d.ambient) := by
    obtain ⟨r₁, r₂, S₁, hS₁, S₂, hS₂, rfl, rfl, hs⟩ := exists_scalar_split (hx := hx) hZ₁ hZ₂
    rw [hPZ, hs]
    exact add_mem (hgood.outer.le₁ ((d.mem_lieMapFixAmb hx h').mpr
        ⟨_, add_mem hY' (scalar_mem_lieCentralizer _ _ r₁ r₂), rfl⟩))
      (hgood.outer.le₂ (add_mem (hgood.inner.le₁ ((txFactorFst hgood).mem _ |>.mpr ⟨S₁, hS₁, rfl⟩))
        (hgood.inner.le₂ ((txFactorSnd hgood).mem _ |>.mpr ⟨S₂, hS₂, rfl⟩))))
  have hXreg := hreg _ hXr hX𝔤 _ hval hyreg
  obtain ⟨hY'r, hZ₁r, hZ₂r⟩ := (isRegularSS_centProd_add_iff hgood hY' hZ₁ hZ₂).mp hXreg
  -- expand
  have hηeq := hVη (a := ⟨_, hmem (h' * z', (s₁ * z₁, s₂ * z₂))⟩) (hXV _ hval)
  unfold descendCentProd
  rw [show descentJac d.lie _ _ = _ from hηeq, hexp _ hXω hX𝔤 hXreg _ hval,
    finsum_eq_sum_of_support_subset (s := hcfin.toFinset) _
      (fun O hO => hcfin.mem_toFinset.2 (Function.support_mul_subset_left _ _ hO)),
    ← Finset.sum_coe_sort hcfin.toFinset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun O _ => ?_
  have hj := jHat_centProd_product hgood ψ (E.symm O).1 (E.symm O).2.1 (E.symm O).2.2
    hY' hY'r hZ₁ hZ₁r hZ₂ hZ₂r
  rw [show nilOrbitCentProd hgood (E.symm O) = O.val from E.apply_symm_apply _] at hj
  rw [hPZ, show jHat _ _ d.bilin ψ O.val (Φ Y' + (Z₁, j Z₂)) = _ from hj]
  ring

/-! ## 3. Invariant neighbourhoods in `T_x(F)` stable under the scalars `C` -/

/-- `U ⊆ T_x(F)` is open, closed, invariant under conjugation and stable under multiplication by the
scalars `c ∈ C`: the analogue for `T_x(F)` of `IsInvariantClopen`, with the open subgroup `C ≤ F^×`
in place of `A_G(F)`.

Non-archimedean by nature; over `ℝ` open invariant sets and smooth invariant functions are used
instead. -/
structure IsTxClopen {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
    (d : GGPData F) {x : ↥(GSpin d.QW)} (C : Subgroup Fˣ) (U : Set ↥(d.torusOf x)) : Prop where
  isOpen : IsOpen U
  isClosed : IsClosed U
  conj_mem : ∀ s t : ↥(d.torusOf x), t ∈ U → s * t * s⁻¹ ∈ U
  txScalar_mul_mem : ∀ c ∈ C, ∀ t ∈ U, d.txScalar x c * t ∈ U

variable {d} in
theorem IsTxClopen.compl {C : Subgroup Fˣ} {U : Set ↥(d.torusOf x)} (hU : d.IsTxClopen C U) :
    d.IsTxClopen C Uᶜ where
  isOpen := hU.isClosed.isOpen_compl
  isClosed := hU.isOpen.isClosed_compl
  conj_mem s t ht h := ht (by
    have := hU.conj_mem s⁻¹ _ h
    rwa [show s⁻¹ * (s * t * s⁻¹) * s⁻¹⁻¹ = t by group] at this)
  txScalar_mul_mem c hc t ht h := ht (by
    have := hU.txScalar_mul_mem c⁻¹ (C.inv_mem hc) _ h
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at this)

variable {d} in
theorem IsTxClopen.iInter {ι : Type*} [Finite ι] {C : Subgroup Fˣ}
    {U : ι → Set ↥(d.torusOf x)} (hU : ∀ i, d.IsTxClopen C (U i)) :
    d.IsTxClopen C (⋂ i, U i) where
  isOpen := isOpen_iInter_of_finite fun i => (hU i).isOpen
  isClosed := isClosed_iInter fun i => (hU i).isClosed
  conj_mem s t ht := Set.mem_iInter.2 fun i => (hU i).conj_mem s t (Set.mem_iInter.1 ht i)
  txScalar_mul_mem c hc t ht :=
    Set.mem_iInter.2 fun i => (hU i).txScalar_mul_mem c hc t (Set.mem_iInter.1 ht i)

/-- The neighbourhood `Ω₁` of a semisimple `s ∈ Ω''` of `exists_txClopen_forall_eq_conj_mul_expA`,
saturated by the compact group `C`: its elements are `c · k (s e^Z) k⁻¹`, `Z ∈ 𝔱_{x, s}` small. -/
private theorem exists_isTxClopen_forall_eq
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {M : Set ↥d.G} {M' : Set ↥(d').G} {M'' : Set ↥(d.torusOf x)} {C : Subgroup Fˣ}
    {Ω' : Set ↥(d').G} {Ω'' : Set ↥(d.torusOf x)}
    (hP : d.IsDiagProductDomain hx M M' M'' Ω' Ω'') (hC : d.IsDiagScalarDomain hx C Ω' Ω'')
    {s : ↥(d.torusOf x)} (hs : s ∈ Ω'') (hss : IsSS F (d.txU s : CliffordAlgebra d.QW))
    {ω₀ : Set (CliffordAlgebra d.QW)} (hω₀ : ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW)) :
    ∃ U : Set ↥(d.torusOf x), d.IsTxClopen C U ∧ U ⊆ Ω'' ∧ s ∈ U ∧
      ∀ t ∈ U, ∃ (c : Fˣ) (k z : ↥(d.torusOf x)) (Z : CliffordAlgebra d.QW),
        t = d.txScalar x c * (k * (s * z) * k⁻¹) ∧ Z ∈ ω₀ ∧ Z ∈ d.txT s ∧
        (d.txU z : CliffordAlgebra d.QW) = expA F Z := by
  obtain ⟨Ω₁, ho, hc, hinv, hsub, hsΩ, hdec⟩ :=
    d.exists_txClopen_forall_eq_conj_mul_expA hx hxss hP hs hss hω₀
  have hcont : Continuous (d.txScalar x) := (continuous_scalarGSpin d.QW).subtype_mk _
  refine ⟨(d.txScalar x '' C) * Ω₁, ⟨ho.mul_left,
    hc.mul_left_of_isCompact (hC.isCompact_scalars.image hcont), ?_, ?_⟩, ?_,
    ⟨1, ⟨1, C.one_mem, map_one _⟩, s, hsΩ, one_mul s⟩, ?_⟩
  · rintro k _ ⟨_, ⟨c, hcC, rfl⟩, t, ht, rfl⟩
    refine ⟨_, ⟨c, hcC, rfl⟩, k * t * k⁻¹, hinv k t ht, ?_⟩
    have hk : k * d.txScalar x c = d.txScalar x c * k := Subtype.ext
      (Subgroup.mem_center_iff.mp (scalarGSpin_mem_center d.QW c) (k : ↥(GSpin d.QW)))
    dsimp only
    rw [← mul_assoc k, hk]
    simp only [mul_assoc]
  · rintro c hcC _ ⟨_, ⟨c', hcC', rfl⟩, t, ht, rfl⟩
    exact ⟨_, ⟨c * c', C.mul_mem hcC hcC', rfl⟩, t, ht, by dsimp only; rw [map_mul, mul_assoc]⟩
  · rintro _ ⟨_, ⟨c, hcC, rfl⟩, t, ht, rfl⟩
    exact hC.txScalar_mul_mem_right c hcC t (hsub ht)
  · rintro _ ⟨_, ⟨c, hcC, rfl⟩, t, ht, rfl⟩
    obtain ⟨k, z, Z, -, rfl, hZω, hZ, hz⟩ := hdec t ht
    exact ⟨c, k, z, Z, rfl, hZω, hZ, hz⟩

/-! ## 4. The splitting near a point -/

omit [IsUltrametricDist F] in
/-- `G_{centProd q} ⊆ G_x` from the same inclusion for centralizers in `C(W) × C(V)`. -/
theorem isCentGood_of_commute {q : ↥(d').G × (↥(d.torusOf x) × ↥(d.torusOf x))}
    (h : ∀ Z : d.ambient, Commute Z (((d.centProd hx q : ↥d.G) : d.ambientˣ) : d.ambient) →
      Commute Z (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient)) : d.IsCentGood hx q :=
  fun _ hg => Subtype.ext (Units.ext (h _
    (congrArg (fun u : ↥d.G => ((u : d.ambientˣ) : d.ambient)) hg)).eq)

/-- A finite sum of products of functions of `a`, `b`, `c` is a finite sum of products of slices
(`exists_trilinear_eval_basis_of_mem_span`). -/
private theorem exists_trilinear_eval_basis_of_eq_sum {A B D κ : Type*} [Fintype κ]
    (f : A → B → D → ℂ) (φ : κ → A → ℂ) (φ₁ : κ → B → ℂ) (φ₂ : κ → D → ℂ)
    (h : ∀ a b c, f a b c = ∑ i, φ i a * φ₁ i b * φ₂ i c) :
    ∃ (n : ℕ) (b₀ : Fin n → B) (c₀ : Fin n → D) (σ₁ : Fin n → Finset A) (β₁ : Fin n → A → ℂ)
      (c₁ : Fin n → D) (σ₂ : Fin n → Finset (A × B)) (β₂ : Fin n → A × B → ℂ),
      ∀ a b c, f a b c = ∑ i, f a (b₀ i) (c₀ i) * (∑ e ∈ σ₁ i, β₁ i e * f e b (c₁ i)) *
        (∑ p ∈ σ₂ i, β₂ i p * f p.1 p.2 c) := by
  refine exists_trilinear_eval_basis_of_mem_span f φ φ₁ (fun b c => ?_) fun a c => ?_
  · rw [show (fun a => f a b c) = ∑ i, (φ₁ i b * φ₂ i c) • φ i from
      funext fun a => by rw [h]; simp [Finset.sum_apply, mul_comm, mul_left_comm]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [show (fun b => f a b c) = ∑ i, (φ i a * φ₂ i c) • φ₁ i from
      funext fun b => by rw [h]; simp [Finset.sum_apply, mul_comm, mul_left_comm]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Local splitting of `θ_x = (η_x^G)^{1/2} θ`**: let `(Ω', Ω'')` be a product good domain at
`diag x` satisfying the conclusions of `exists_nhds_isDiagProductDomain_hcent_ambient`, with scalar
group `C`.  Every `(k', k₁, k₂) ∈ Ω' × Ω'' × Ω''` has a neighbourhood `Ω'₀ × U₁ × U₂`, with `Ω'₀`
open, closed and invariant (also under `A_{G'_x}(F)`), and `U₁, U₂ ⊆ Ω''` open, closed, invariant
and `C`-stable, on whose regular points

  `θ_x(g', t₁, t₂) =
    ∑_i θ_x(g', y_i, z_i) · (∑_a β_i(a) θ_x(a, t₁, z'_i)) · (∑_p γ_i(p) θ_x(p, t₂))`

for finitely many regular sample points of `Ω'₀`, `U₁`, `U₂`.

Non-archimedean.  Real counterpart: Beuzart-Plessis, Astérisque 418, Prop. 4.4.1(v), pp. 91–92;
there the local expansions are only asymptotic, and an element of `QC(Ω₁ × Ω₂)` is a limit of such
finite sums, in the completed tensor product `QC(Ω₁) ⊗̂ QC(Ω₂)`, not a finite sum. -/
theorem exists_local_tensor_split_centProd
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hW' : ¬ IsHypPlane (d').QW) (hV' : ¬ IsHypPlane (d').QV)
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    {M : Set ↥d.G} {M' : Set ↥(d').G} {M'' : Set ↥(d.torusOf x)} {C : Subgroup Fˣ}
    {Ω' : Set ↥(d').G} {Ω'' : Set ↥(d.torusOf x)}
    (hP : d.IsDiagProductDomain hx M M' M'' Ω' Ω'') (hC : d.IsDiagScalarDomain hx C Ω' Ω'')
    (hfix : ∀ t ∈ Ω'', fixedSub (t : ↥(GSpin d.QW)) = fixedSub x)
    (hcent : ∀ g' ∈ ((d').AG : Set ↥(d').G) * Ω', ∀ t₁ ∈ Ω'', ∀ t₂ ∈ Ω'',
      (∀ Z : d.ambient,
        Commute Z (((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient) →
        Commute Z (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient)) ∧
      descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
        ((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ) ≠ 0)
    {k' : ↥(d').G} (hk' : k' ∈ Ω') {k₁ k₂ : ↥(d.torusOf x)} (hk₁ : k₁ ∈ Ω'') (hk₂ : k₂ ∈ Ω'') :
    ∃ (Ω'₀ : Set ↥(d').G) (U₁ U₂ : Set ↥(d.torusOf x)),
      IsInvariantClopen (d') Ω'₀ ∧ Ω'₀ ⊆ ((d').AG : Set ↥(d').G) * Ω' ∧ k' ∈ Ω'₀ ∧
      d.IsTxClopen C U₁ ∧ U₁ ⊆ Ω'' ∧ k₁ ∈ U₁ ∧ d.IsTxClopen C U₂ ∧ U₂ ⊆ Ω'' ∧ k₂ ∈ U₂ ∧
      ∃ (n : ℕ)
        (t₁₀ : Fin n → ↥(U₁ ∩ d.txAmbEquiv x ⁻¹' regularSet (d.txAmb x) (d.lieTx x)))
        (t₂₀ : Fin n → ↥(U₂ ∩ d.txAmbEquiv x ⁻¹' regularSet (d.txAmb x) (d.lieTx x)))
        (σ₁ : Fin n → Finset ↥(Ω'₀ ∩ regularSet (d').G (d').lie))
        (β₁ : Fin n → ↥(Ω'₀ ∩ regularSet (d').G (d').lie) → ℂ)
        (t₂₁ : Fin n → ↥(U₂ ∩ d.txAmbEquiv x ⁻¹' regularSet (d.txAmb x) (d.lieTx x)))
        (σ₂ : Fin n → Finset (↥(Ω'₀ ∩ regularSet (d').G (d').lie) ×
          ↥(U₁ ∩ d.txAmbEquiv x ⁻¹' regularSet (d.txAmb x) (d.lieTx x))))
        (β₂ : Fin n → ↥(Ω'₀ ∩ regularSet (d').G (d').lie) ×
          ↥(U₁ ∩ d.txAmbEquiv x ⁻¹' regularSet (d.txAmb x) (d.lieTx x)) → ℂ),
        ∀ (g' : ↥(Ω'₀ ∩ regularSet (d').G (d').lie))
          (t₁ : ↥(U₁ ∩ d.txAmbEquiv x ⁻¹' regularSet (d.txAmb x) (d.lieTx x)))
          (t₂ : ↥(U₂ ∩ d.txAmbEquiv x ⁻¹' regularSet (d.txAmb x) (d.lieTx x))),
          d.descendCentProd hx θ g' t₁ t₂ = ∑ i,
            d.descendCentProd hx θ g' (t₁₀ i) (t₂₀ i) *
              (∑ a ∈ σ₁ i, β₁ i a * d.descendCentProd hx θ a t₁ (t₂₁ i)) *
              (∑ p ∈ σ₂ i, β₂ i p * d.descendCentProd hx θ p.1 p.2 t₂) := by
  obtain ⟨ψ⟩ := nonempty_nontrivialAddChar (F := F)
  have hsub : Ω' ⊆ ((d').AG : Set ↥(d').G) * Ω' := fun g hg => ⟨1, one_mem _, g, hg, one_mul g⟩
  -- Step 1: semisimple parts of the three coordinates
  obtain ⟨h', hh'ss, N', hN', hN'nil, hk'N⟩ := exists_eq_mul_expA_nilpotent (d') k'
  have hh'Ω : h' ∈ Ω' := semisimplePart_mem_of_mem (d') hP.isClosed_left hP.conj_mem_left hh'ss hN'
    hN'nil hk'N hk'
  have hT : ∀ k ∈ Ω'', ∃ s ∈ Ω'', IsSS F (d.txU s : CliffordAlgebra d.QW) ∧
      ∀ U, d.IsTxClopen C U → s ∈ U → k ∈ U := fun k hk => by
    obtain ⟨s, hs, N, hN, hNnil, hkN⟩ := d.exists_eq_mul_expA_nilpotent_tx k
    obtain ⟨hNT, hNs⟩ := mem_lieCentralizer.mp hN
    obtain ⟨h1, h2⟩ := d.semisimplePart_mem_and_mem_of_semisimplePart_tx hx hxss hs
      (mem_lieCentralizer.mpr ⟨hNT.1, hNs⟩) hNnil hkN
      (hcent 1 (hsub hP.one_mem_left) k hk _ hP.self_mem_right).1
    exact ⟨s, h1 hP.isClosed_right hP.conj_mem_right hk, hs,
      fun U hU hsU => h2 hU.isOpen hU.conj_mem hsU⟩
  obtain ⟨s₁, hs₁, hs₁ss, hks₁⟩ := hT k₁ hk₁
  obtain ⟨s₂, hs₂, hs₂ss, hks₂⟩ := hT k₂ hk₂
  -- Step 2: the expansion at `(h', s₁, s₂)` and the three invariant neighbourhoods
  obtain ⟨hc₀, hη₀⟩ := hcent h' (hsub hh'Ω) s₁ hs₁ s₂ hs₂
  have hgood : d.IsGoodCentProd hx h' s₁ s₂ := ⟨hxss, hh'ss, hfix s₁ hs₁, hfix s₂ hs₂, hs₁ss, hs₂ss,
    d.isCentGood_of_commute hx hc₀⟩
  obtain ⟨ω', hω', ω₁, hω₁, ω₂, hω₂, κ, _, φ', φ₁, φ₂, hφ⟩ :=
    d.exists_nhds_descendCentProd_eq_sum hx ψ (hθ.1 ψ) hgood hη₀
  obtain ⟨Ω, hΩ, hh'Ω₀, hΩdec⟩ :=
    exists_isInvariantClopen_forall_eq_AG_mul_conj_mul_expA (d') h' hh'ss hω'
  obtain ⟨U₁, hU₁, hU₁Ω, hsU₁, hU₁dec⟩ := d.exists_isTxClopen_forall_eq hx hxss hP hC hs₁ hs₁ss hω₁
  obtain ⟨U₂, hU₂, hU₂Ω, hsU₂, hU₂dec⟩ := d.exists_isTxClopen_forall_eq hx hxss hP hC hs₂ hs₂ss hω₂
  have hA := d.isInvariantClopen_AG_mul_left hx hP
  have hΩ'₀ : IsInvariantClopen (d') (Ω ∩ (((d').AG : Set ↥(d').G) * Ω')) :=
    ⟨hΩ.1.inter hA.1, hΩ.2.1.inter hA.2.1,
      fun g y hy => ⟨hΩ.2.2.1 g y hy.1, hA.2.2.1 g y hy.2⟩,
      fun a y hy => ⟨hΩ.2.2.2 a y hy.1, hA.2.2.2 a y hy.2⟩⟩
  refine ⟨_, U₁, U₂, hΩ'₀, Set.inter_subset_right, mem_of_semisimplePart_mem (d') hΩ'₀.1 hΩ'₀.2.2.1
    hh'ss hN' hN'nil hk'N ⟨hh'Ω₀, hsub hh'Ω⟩, hU₁, hU₁Ω, hks₁ U₁ hU₁ hsU₁, hU₂, hU₂Ω,
    hks₂ U₂ hU₂ hsU₂, ?_⟩
  -- Step 3: one decomposition of each point, separately in each variable
  choose aP haP kP zP _ hgP YP hYω hYc hzP using
    fun p : ↥((Ω ∩ (((d').AG : Set ↥(d').G) * Ω')) ∩ regularSet (d').G (d').lie) =>
      hΩdec p.val p.property.1.1
  choose a₁ a₂ haa using fun p => (d').exists_eq_scalarPair_of_mem_AG hW' hV' (haP p)
  choose c₁ l₁ z₁ Z₁ ht₁ hZ₁ω hZ₁ hz₁ using
    fun p : ↥(U₁ ∩ d.txAmbEquiv x ⁻¹' regularSet (d.txAmb x) (d.lieTx x)) =>
      hU₁dec p.val p.property.1
  choose c₂ l₂ z₂ Z₂ ht₂ hZ₂ω hZ₂ hz₂ using
    fun p : ↥(U₂ ∩ d.txAmbEquiv x ⁻¹' regularSet (d.txAmb x) (d.lieTx x)) =>
      hU₂dec p.val p.property.1
  -- Step 4: `θ_x` is a finite sum of products, so the linear algebra applies
  refine exists_trilinear_eval_basis_of_eq_sum
    (fun (g' : ↥((Ω ∩ (((d').AG : Set ↥(d').G) * Ω')) ∩ regularSet (d').G (d').lie))
      (t₁ : ↥(U₁ ∩ d.txAmbEquiv x ⁻¹' regularSet (d.txAmb x) (d.lieTx x)))
      (t₂ : ↥(U₂ ∩ d.txAmbEquiv x ⁻¹' regularSet (d.txAmb x) (d.lieTx x))) =>
      d.descendCentProd hx θ g' t₁ t₂)
    (fun i p => (((χ.chiW (a₁ p) * χ.chiV (a₂ p))⁻¹ : Circle) : ℂ) * φ' i (YP p))
    (fun i p => (((χ.chiW (c₁ p))⁻¹ : Circle) : ℂ) * φ₁ i (Z₁ p))
    (fun i p => (((χ.chiV (c₂ p))⁻¹ : Circle) : ℂ) * φ₂ i (Z₂ p)) fun g' t₁ t₂ => ?_
  have hreg : d.centProd hx (g'.val, (t₁.val, t₂.val)) ∈ regularSet d.G d.lie :=
    d.isRegularSS_centProd hx hxss (hfix _ (hU₁Ω t₁.property.1)) (hfix _ (hU₂Ω t₂.property.1))
      (d.isCentGood_of_commute hx
        (hcent _ g'.property.1.2 _ (hU₁Ω t₁.property.1) _ (hU₂Ω t₂.property.1)).1)
      g'.property.2 t₁.property.2 t₂.property.2
  have hg'e : g'.val = (d').scalarPair (a₁ g') (a₂ g') * (kP g' * (h' * zP g') * (kP g')⁻¹) := by
    rw [← haa]; exact hgP g'
  rw [hg'e, ht₁ t₁, ht₂ t₂] at hreg
  obtain ⟨hyreg, hval⟩ := d.descendCentProd_mul_conj hx hxss hθ _ _ _ _ _ _ _ _ _ _ hreg
  rw [hg'e, ht₁ t₁, ht₂ t₂, hval, hφ _ _ _ _ _ _ (hYω g') (hYc g') (hzP g') (hZ₁ω t₁) (hZ₁ t₁)
    (hz₁ t₁) (hZ₂ω t₂) (hZ₂ t₂) (hz₂ t₂) hyreg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end GGPData

end GSpinGGP
