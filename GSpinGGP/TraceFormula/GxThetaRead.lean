/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.CentralizerSymmetry
import GSpinGGP.TraceFormula.ThetaFGlobal

/-!
# `θ^{G_x}_φ` at the points `centProd (g', s₁, s₂)` with `s₁`, `s₂` elliptic regular

Let `x ∈ GSpin(W)(F)` be semisimple and `G_x = Z_G(diag x)`, the image of
`centProd : G'_x × T_x × T_x → G` (`range_centProd`; Beuzart-Plessis, Astérisque 418, (11.1.1),
p. 234: `G_x = G'_x × G''_x`, `G''_x = H''_x × H''_x`, here with the centres of the factors
identified along the antidiagonal kernel `centProd_eq_one_iff`).  For a function `φ` on `G(F)`
whose restriction to `G_x(F)` is strongly cuspidal,
BP §5.2, p. 109, applied to the group `G_x`, gives at a regular `y ∈ G_x(F)`
`θ^{G_x}_φ(y) = (−1)^{a_{G_x} − a_{M(y)}} ν(G_{x,y})⁻¹ D^{G_x}(y)^{−1/2} J^{G_x}_{M(y)}(y, φ)`,
`M(y)` the centralizer of `A_{G_{x,y}}` in `G_x`.  This file defines the value of that formula at
the points `y = centProd (g', s₁, s₂)` with `g'` regular in `G'_x` and `s₁`, `s₂ ∈ txEllRegSet x`
(`IsReadPoint`), written through the factors:

`gxThetaRead φ y = θ^{G'_x}_Φ(g')`, `Φ(h') = ∫_{T_x(F)/F^×} ∫_{T_x(F)/F^×}`
`φ(centProd (h', q₁⁻¹ s₁ q₁, q₂⁻¹ s₂ q₂)) dq₁ dq₂` (`txPartialOrbital`, measures `txQuotMeasure`),
`θ^{G'_x} = thetaF (d.restrictFix x hx)`.

**What is identified, and how.**  Everything in this paragraph is prose, not formalized: the
definitions are the formula above, the identification with BP's `θ^{G_x}_φ` is the reason for
them, and what Lean proves about them is listed under "Main definitions and results".  The
identification is claimed at read points `y` **regular in `G`**, e.g. the read points of a
`G`-good neighbourhood `Ω_x` of `diag x`, where `G_y = (G_x)_y` (BP, proof of Lemma 11.1.1,
pp. 236–237); at other read points `gxThetaRead` is just the formula.

* *Levi and sign.*  As `sᵢ` is elliptic regular in `T_x`, `A_{(T_x)_{sᵢ}} = A_{T_x} = G_m`.  The
  kernel `K ≅ G_m × G_m` of `centProd` is a split torus mapping isomorphically onto the two `T_x`
  centres, so `centProd` restricts to `F`-isomorphisms `A_{(G'_x)_{g'}} ≅ A_{G_{x,y}}` and
  `A_{G'_x} ≅ A_{G_x}`.  Hence `M(y) = centProd (M(g') × T_x × T_x)` and
  `a_{G_x} − a_{M(y)} = a_{G'_x} − a_{M(g')}`.
* *Weight.*  The parabolic subgroups of `G_x` containing `M(y)` are the images of
  `P' × T_x × T_x`.  The isomorphism `(A_{G'_x} ⊆ A_{M(g')}) ≅ (A_{G_x} ⊆ A_{M(y)})` carries the
  lattice `proj_M^G(H_M(A_M(F)))` of BP §1.6, p. 30 (covolume `1`) of `G'_x` onto that of `G_x`,
  with determinant `1`; the characters of `M(y)` trivial on `A_{G_x}` are trivial on the two
  `T_x` factors; and a special maximal compact subgroup `K_{G_x}` of `G_x(F)` in good position
  for `M(y)` can be taken to contain `centProd (K' × K_T × K_T)`, for `K'`, `K_T` special maximal
  compact subgroups of `G'_x(F)`, `T_x(F)` (containment suffices for the Iwasawa decomposition;
  equality can fail for ramified tori).  So `v_{M(y)}(centProd (h', t₁, t₂)) = v_{M(g')}(h')`
  with constant `1`.
* *Discriminant.*  `D^{G_x}(y) = D^{G'_x}(g') D^{T_x}(s₁) D^{T_x}(s₂)`, and the factors `D^{±1/2}`
  cancel between `D^{G_x}(y)^{−1/2}` and `J`.
* *Centralizer.*  `G_{x,y}` is the image of `(G'_x)_{g'} × (T_x)_{s₁} × (T_x)_{s₂}`: over `F̄`, the
  preimage of `G_{x,y}` in the product is connected (`G_{x,y} = G_y` is a torus, as `y` is
  regular in `G` and `G_der` is simply connected, and `K` is a torus), and contains that product
  with finite index (a `q` with `q⁻¹ (g', s₁, s₂) q` in the kernel coset moves `(g', s₁, s₂)` by
  an element of order `2`, comparing similitude norms).  On `F`-points, `H¹(F, K) = 1` (Hilbert's
  Theorem 90, `K` being a split torus) gives `G_{x,y}(F) = centProd ((G'_x)_{g'}(F) ×
  (T_x)_{s₁}(F) × (T_x)_{s₂}(F))`, so `G_{x,y}(F)\G_x(F)` is the product of the three quotients.
* *Measures.*  The Haar measure on `G_x(F)` is `gxFactorMeasure`
  (`TraceFormula/GxFactorMeasure.lean`): the quotient of the product of `Measure.haar` on
  `G'_x(F)` and `Measure.haar` on both `T_x(F)` factors by `d_c k` on `K(F)` (`kerDc`).  Here
  `dt` on `T_x(F)` is `Measure.haar`, not BP's measure of §1.6, p. 30.  On the torus
  `(G'_x)_{g'} × (T_x)_{s₁} × (T_x)_{s₂}`, `d_c t' ⊗ d_c s₁ ⊗ d_c s₂ = d_c t_y ⊗ d_c k` with
  constant `1`: the splitting of `K(F) → A_{(G'_x)_{g'}}(F) × F^× × F^× → A_{G_{x,y}}(F)` matches
  the maximal compact subgroups, and the quotients of the torus and of `G_{x,y}` by their split
  centres are the same compact group.  So `d_c k` cancels, and `ν(G_{x,y})⁻¹ ∫_{G_{x,y}(F)\G_x(F)}`
  for `gxFactorMeasure / d_c t_y` splits, with constant `1`, as the `G'_x` integral of
  `θ^{G'_x}` (`thetaF`, with `Measure.haar` on `G'_x(F)` and `d_c t'`) times the two `T_x`
  integrals over `(T_x)_{sᵢ}(F)\T_x(F)`; each of those is the integral over `T_x(F)/F^×` for
  `dt / d_c a` (`txQuotMeasure`, `isTxDcQuotient_txQuotMeasure`; `(T_x)_{sᵢ}(F)/F^×` has mass `1`
  for `d_c sᵢ / d_c a`).
* *Strong cuspidality.*  If `φ|_{G_x(F)}` is strongly cuspidal, so is `Φ = txPartialOrbital φ s₁ s₂`
  on `G'_x(F)` (compact support as the similitude norms of `q⁻¹ sᵢ q` are fixed; strong
  cuspidality by Fubini over the unipotent radicals `U' ≅ U_Q`), so the `K`-independence of
  `J^{G'_x}_{M(g')}` (BP Lemma 5.2.1(ii), p. 109) applies.

## Main definitions and results

* `txPartialOrbital φ s₁ s₂`, `IsReadPoint`, `gxThetaRead φ`.
* `gxThetaRead_centProd`: the value at a read point `centProd (g', s₁, s₂)` is
  `θ^{G'_x}_{txPartialOrbital φ s₁ s₂}(g')` for **every** preimage, as the preimages differ by
  central elements (`txPartialOrbital_mul_txScalar`, `thetaF_translate_AG`).
* `txPartialOrbital_prodFn`: for `φ = prodFn f' f₁ f₂` (matched characters),
  `Φ = f' · θ^{T_x}_{f₁}(s₁) θ^{T_x}_{f₂}(s₂)` (`txThetaEll`).
-/

noncomputable section

open MeasureTheory

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

/-! ## Translation of `θ_f` by `A_G(F)` -/

/-! ## Translation of `θ_f` by `A_G(F)` -/

section Translate

variable [IsUltrametricDist F] (d : GGPData F)

/-- **`θ_{f(a⁻¹ ·)}(a x) = θ_f(x)` for one presentation**, `a ∈ A_G(F)`: `G_{a x}(F) = G_x(F)`
and `g⁻¹ (a x) g = a (g⁻¹ x g)` (`a` central). -/
theorem ReducedLeviDatum.thetaFBP_translate_AG (L : d.ReducedLeviDatum)
    (K : d.IwasawaK L.toFlagLeviDatum) (f : ↥d.G → ℂ) (a : ↥d.AG) (x : ↥d.G) :
    L.thetaFBP K (fun g => f ((a : ↥d.G)⁻¹ * g)) ((a : ↥d.G) * x) = L.thetaFBP K f x := by
  rw [ReducedLeviDatum.thetaFBP_eq_integral, ReducedLeviDatum.thetaFBP_eq_integral,
    L.integral_orbQuotMeasure_dcMeasure_congr (d.centG_mul_AG x a.property)]
  unfold weightedIntegrand
  have hc : ∀ g : ↥d.G, (a : ↥d.G)⁻¹ * (g⁻¹ * ((a : ↥d.G) * x) * g) = g⁻¹ * x * g := fun g => by
    have hb := Subgroup.mem_center_iff.mp (d.AG_le_center a.property) g⁻¹
    rw [← mul_assoc g⁻¹, hb, mul_assoc, mul_assoc, inv_mul_cancel_left, ← mul_assoc]
  simp_rw [hc]

/-- **`θ_{f(a⁻¹ ·)}(a x) = θ_f(x)`** for `a ∈ A_G(F)` and every function `f`. -/
theorem thetaF_translate_AG (f : ↥d.G → ℂ) (a : ↥d.AG) (x : ↥d.G) :
    thetaF d (fun g => f ((a : ↥d.G)⁻¹ * g)) ((a : ↥d.G) * x) = thetaF d f x := by
  by_cases hx : x ∈ regularSet d.G d.lie
  · have hax := mul_mem_regularSet_of_mem_AG d a hx
    have hc := d.centG_mul_AG x a.property
    unfold thetaF
    rw [ite_eq_left hax, ite_eq_left hx, hc]
    cases d.thetaPres (d.centG x) with
    | none => rfl
    | some p => exact ReducedLeviDatum.thetaFBP_translate_AG d p.1 p.2 f a x
  · have hax : (a : ↥d.G) * x ∉ regularSet d.G d.lie := fun h => by
      have := mul_mem_regularSet_of_mem_AG d a⁻¹ h
      rw [Subgroup.coe_inv, inv_mul_cancel_left] at this
      exact hx this
    rw [thetaF_of_not_mem hx, thetaF_of_not_mem hax]

end Translate

variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-! ## The definitions -/

/-- **The partial orbital integral over the two `T_x` factors**:
`h' ↦ ∫_{T_x(F)/F^×} ∫_{T_x(F)/F^×} φ(centProd (h', q₁⁻¹ s₁ q₁, q₂⁻¹ s₂ q₂)) dq₁ dq₂` for the
measure `txQuotMeasure` (`dt / d_c a`), the inner integral in `q₂`. -/
def txPartialOrbital [IsUltrametricDist F] (φ : ↥d.G → ℂ) (s₁ s₂ : ↥(d.torusOf x))
    (h' : ↥(d.restrictFix x hx).G) : ℂ :=
  ∫ q₁, d.txOrbitFn x (fun a => ∫ q₂, d.txOrbitFn x
    (fun b => φ (d.centProd hx (h', (a, b)))) s₂ q₂ ∂d.txQuotMeasure x) s₁ q₁ ∂d.txQuotMeasure x

/-- **The read points**: `y = centProd (g', s₁, s₂)` with `g'` regular in `G'_x(F)` and `s₁`, `s₂`
elliptic regular in `T_x(F)`. -/
def IsReadPoint (y : ↥d.G) : Prop :=
  ∃ p : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)), d.centProd hx p = y ∧
    p.1 ∈ regularSet (d.restrictFix x hx).G (d.restrictFix x hx).lie ∧
    p.2.1 ∈ d.txEllRegSet x ∧ p.2.2 ∈ d.txEllRegSet x

open Classical in
/-- **Beuzart-Plessis' `θ^{G_x}_φ` at the read points** (Astérisque 418, §5.2, p. 109, for the
group `G_x`; see the module docstring for the identification):
`θ^{G'_x}_{txPartialOrbital φ s₁ s₂}(g')` at `y = centProd (g', s₁, s₂)` (a chosen preimage; the
value does not depend on it, `gxThetaRead_centProd`), and `0` at the other points of `G(F)`,
where it is not BP's `θ^{G_x}_φ` and is not used. -/
def gxThetaRead [IsUltrametricDist F] (φ : ↥d.G → ℂ) (y : ↥d.G) : ℂ :=
  if h : d.IsReadPoint hx y then
    thetaF (d.restrictFix x hx) (d.txPartialOrbital hx φ h.choose.2.1 h.choose.2.2) h.choose.1
  else 0

/-! ## Basic properties -/

variable {d hx}

/-- `txOrbitFn` of `f` at `s c` is `txOrbitFn` of `f(· c)` at `s`, for a scalar `c`. -/
theorem txOrbitFn_mul_txScalar (f : ↥(d.torusOf x) → ℂ) (s : ↥(d.torusOf x)) (c : Fˣ)
    (q : d.TorusQuot (d.torusOf x)) :
    d.txOrbitFn x f (s * d.txScalar x c) q =
      d.txOrbitFn x (fun a => f (a * d.txScalar x c)) s q := by
  induction q using QuotientGroup.induction_on with
  | H y =>
    simp only [txOrbitFn_mk]
    congr 1
    have hc : Commute (d.txScalar x c) y :=
      Subtype.ext (scalarGSpin_commute d.QW c (y : ↥(GSpin d.QW)))
    simp only [mul_assoc, hc.eq]

/-- `txOrbitFn` commutes with multiplication by a constant on the left. -/
theorem txOrbitFn_const_mul (c : ℂ) (f : ↥(d.torusOf x) → ℂ) (s : ↥(d.torusOf x))
    (q : d.TorusQuot (d.torusOf x)) :
    d.txOrbitFn x (fun a => c * f a) s q = c * d.txOrbitFn x f s q := by
  induction q using QuotientGroup.induction_on with
  | H y => rfl

/-- `txOrbitFn` commutes with multiplication by a constant on the right. -/
theorem txOrbitFn_mul_const (c : ℂ) (f : ↥(d.torusOf x) → ℂ) (s : ↥(d.torusOf x))
    (q : d.TorusQuot (d.torusOf x)) :
    d.txOrbitFn x (fun a => f a * c) s q = d.txOrbitFn x f s q * c := by
  induction q using QuotientGroup.induction_on with
  | H y => rfl

section Ultrametric

variable [IsUltrametricDist F]

/-- `gxThetaRead φ` vanishes off the read points. -/
theorem gxThetaRead_of_not_isReadPoint (φ : ↥d.G → ℂ) {y : ↥d.G} (hy : ¬ d.IsReadPoint hx y) :
    d.gxThetaRead hx φ y = 0 := by
  rw [gxThetaRead, dite_eq_right hy]

/-- **Moving the scalars of the `T_x` arguments to `G'_x`**:
`Φ_{s₁ c₁, s₂ c₂}(h') = Φ_{s₁, s₂}(scalarPair c₁ c₂ · h')`, from
`centProd (scalarPair c₁ c₂, c₁⁻¹, c₂⁻¹) = 1`. -/
theorem txPartialOrbital_mul_txScalar (φ : ↥d.G → ℂ) (s₁ s₂ : ↥(d.torusOf x)) (c₁ c₂ : Fˣ)
    (h' : ↥(d.restrictFix x hx).G) :
    d.txPartialOrbital hx φ (s₁ * d.txScalar x c₁) (s₂ * d.txScalar x c₂) h' =
      d.txPartialOrbital hx φ s₁ s₂ ((d.restrictFix x hx).scalarPair c₁ c₂ * h') := by
  have hcp : ∀ a b : ↥(d.torusOf x),
      d.centProd hx (h', (a * d.txScalar x c₁, b * d.txScalar x c₂)) =
        d.centProd hx ((d.restrictFix x hx).scalarPair c₁ c₂ * h', (a, b)) := by
    intro a b
    have hz : d.centProd hx (1, (d.txScalar x c₁, d.txScalar x c₂)) =
        d.centProd hx ((d.restrictFix x hx).scalarPair c₁ c₂, (1, 1)) := by
      rw [centProd_one_txScalar hx, centProd_apply, fixEmbed_scalarPair]
      exact (mul_one _).symm.trans (congrArg _ (map_one d.pair).symm)
    have hcomm : Commute ((d.restrictFix x hx).scalarPair c₁ c₂) h' :=
      Subtype.ext (Units.ext ((d.restrictFix x hx).scalarPair_commute c₁ c₂ _))
    calc d.centProd hx (h', (a * d.txScalar x c₁, b * d.txScalar x c₂))
        = d.centProd hx ((h', (a, b)) * (1, (d.txScalar x c₁, d.txScalar x c₂))) := by
          congr 1; ext <;> simp
      _ = d.centProd hx ((h', (a, b)) * ((d.restrictFix x hx).scalarPair c₁ c₂, (1, 1))) := by
          rw [map_mul, map_mul, hz]
      _ = d.centProd hx ((d.restrictFix x hx).scalarPair c₁ c₂ * h', (a, b)) := by
          congr 1; ext <;> simp [hcomm.eq]
  unfold txPartialOrbital
  simp_rw [txOrbitFn_mul_txScalar, hcp]

/-- **The value at a read point, for every preimage**: if `centProd (g', s₁, s₂)` is a read point,
`gxThetaRead φ (centProd (g', s₁, s₂)) = θ^{G'_x}_{txPartialOrbital φ s₁ s₂}(g')`.  Two preimages
differ by `(scalarPair c₁ c₂, c₁⁻¹, c₂⁻¹)` (`centProd_eq_one_iff`), and `scalarPair c₁ c₂` lies in
`A_{G'_x}(F)` (`thetaF_translate_AG`, `txPartialOrbital_mul_txScalar`). -/
theorem gxThetaRead_centProd (φ : ↥d.G → ℂ)
    (p : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)))
    (hp : d.IsReadPoint hx (d.centProd hx p)) :
    d.gxThetaRead hx φ (d.centProd hx p) =
      thetaF (d.restrictFix x hx) (d.txPartialOrbital hx φ p.2.1 p.2.2) p.1 := by
  rw [gxThetaRead, dite_eq_left_of_eq_true (eq_true hp)]
  set q := hp.choose
  have hq : d.centProd hx q = d.centProd hx p := hp.choose_spec.1
  have h1 : d.centProd hx (q⁻¹ * p) = 1 := by rw [map_mul, map_inv, hq, inv_mul_cancel]
  obtain ⟨c₁, c₂, e0, e1, e2⟩ := (d.centProd_eq_one_iff hx _ _).1 h1
  set n := (d.restrictFix x hx).scalarPair c₁ c₂
  have hp1 : p.1 = n * q.1 := by
    have hcomm : Commute n q.1 :=
      Subtype.ext (Units.ext ((d.restrictFix x hx).scalarPair_commute c₁ c₂ _))
    have : p.1 = q.1 * (q⁻¹.1 * p.1) := by simp
    rw [this, e0]
    exact hcomm.eq.symm
  have hp2 : p.2.1 = q.2.1 * d.txScalar x c₁⁻¹ := by
    have : p.2.1 = q.2.1 * (q⁻¹ * p).2.1 := by simp
    rw [this]
    exact congrArg _ (Subtype.ext e1)
  have hp3 : p.2.2 = q.2.2 * d.txScalar x c₂⁻¹ := by
    have : p.2.2 = q.2.2 * (q⁻¹ * p).2.2 := by simp
    rw [this]
    exact congrArg _ (Subtype.ext e2)
  have hΦ : d.txPartialOrbital hx φ p.2.1 p.2.2 = fun h' =>
      d.txPartialOrbital hx φ q.2.1 q.2.2
        (((⟨n, (d.restrictFix x hx).scalarPair_mem_AG c₁ c₂⟩ : ↥(d.restrictFix x hx).AG) :
          ↥(d.restrictFix x hx).G)⁻¹ * h') := by
    funext h'
    rw [hp2, hp3, txPartialOrbital_mul_txScalar]
    congr 1
  rw [hΦ, hp1]
  exact (thetaF_translate_AG (d.restrictFix x hx) _
    ⟨n, (d.restrictFix x hx).scalarPair_mem_AG c₁ c₂⟩ q.1).symm

/-- **The partial orbital integral of a function of product type**: for `φ = prodFn f' f₁ f₂`
with the matching of `prodFn_centProd`,
`txPartialOrbital φ s₁ s₂ h' = f'(h') θ^{T_x}_{f₁}(s₁) θ^{T_x}_{f₂}(s₂)` (`txThetaEll`). -/
theorem txPartialOrbital_prodFn {χ' : CentralCharOn (d.restrictFix x hx)}
    {χW χV : Fˣ →* Circle} {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : IsChiEquivariant (d.restrictFix x hx) χ' f') (h₁ : d.IsTxChiEquivariant x χW f₁)
    (h₂ : d.IsTxChiEquivariant x χV f₂)
    (hχ : ∀ c₁ c₂ : Fˣ, χ'.toHom ⟨(d.restrictFix x hx).scalarPair c₁ c₂,
      (d.restrictFix x hx).scalarPair_mem_AG c₁ c₂⟩ = χW c₁ * χV c₂)
    (s₁ s₂ : ↥(d.torusOf x)) (h' : ↥(d.restrictFix x hx).G) :
    d.txPartialOrbital hx (d.prodFn hx f' f₁ f₂) s₁ s₂ h' =
      f' h' * d.txThetaEll x f₁ s₁ * d.txThetaEll x f₂ s₂ := by
  unfold txPartialOrbital txThetaEll
  simp_rw [prodFn_centProd hf' h₁ h₂ hχ, txOrbitFn_const_mul, integral_const_mul,
    txOrbitFn_mul_const, integral_mul_const, txOrbitFn_const_mul, integral_const_mul]

end Ultrametric

end GGPData

end GSpinGGP
