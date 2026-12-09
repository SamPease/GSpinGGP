/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HDescent
import GSpinGGP.Foundations.DescentJacobianRestrict

/-!
# `𝔥⁰` as a Lie algebra, and the descent Jacobians on the descent domain in `H(F)`

* `conj_sub_mem_flagUnipLie`: for `n` in the unipotent radical `N_F` of a flag and `Y ∈ 𝔭_F`
  traceless, `n Y n⁻¹ − Y ∈ 𝔫_F` (`Ad n` is trivial on `𝔭_F / 𝔫_F`).
* `lieHZero`: `𝔥⁰ = so(W) ⊕ 𝔫 = Lie(H/A_{G,H})` (`lieH0`) is a Lie subalgebra of
  `C(W) × C(V)`; `conj_mem_lieH0`: it is stable under `Ad h`, `h ∈ H(F)`.
* `lieH`: `𝔥 = 𝔥⁰ ⊕ F·(1, 1) = Lie(H)` as a Lie subalgebra, `𝔥 ⊆ 𝔤`, `Ad(H(F))`-stable
  (`conjAd_mem_lieH`), with `𝔥⁰ ∩ F·(1, 1) = 0` (`disjoint_lieH0_span_one`).
* For the descent domain `Ω = A_{G,H}(F) · (Ω_x ∩ H(F))` (`descentDomainH`) of a `G`-good
  `Ω_x` at `diag x`:
  - `descentJac_lie_ne_zero_of_mem_descentDomainH`: `η^G_{diag x}(y) ≠ 0` for `y ∈ Ω`;
  - `descentJac_lieHZero_ne_zero_of_mem_descentDomainH`: `η^{H̄}_{x̄}(y) ≠ 0` for `y ∈ Ω`, with
    `η^{H̄}_{x̄}(y) = |det(1 − Ad y)|_{𝔥⁰/𝔥⁰_x}|`: the inclusion `𝔥⁰/𝔥⁰_x → 𝔤/𝔤_x` is injective and
    `Ad y`-equivariant (`descentJac_ne_zero_of_le`);
  - `descentJac_lieH_ne_zero_iff`, `descentJac_lieH_ne_zero_of_mem_descentDomainH`: the same for
    `𝔥` in place of `𝔥⁰` (the central direction lies in every centralizer);
  - `descentJac_gspin_ne_zero_of_mem_descentDomainH`: `η^{GSpin(W)}_x(y_W) ≠ 0` for `y ∈ Ω`, the
    Jacobian of the image of `Ω` in the reductive quotient `GSpin(W)` of `H`, from
    `η^G_{diag x}(y) ≠ 0` applied to the elements `(Y, 0)`, `Y ∈ gspin(W)`, of `𝔤`.

These are the conditions on the Jacobians in the semisimple descent formula of
Beuzart-Plessis, Astérisque 418, (3.2.4)–(3.2.5) (p. 63) at `H/A_{G,H}` and the image of
`diag x`, for the domain of the proof of Prop 11.6.1 (p. 251).
-/

noncomputable section

open Filter Topology Pointwise Set CliffordAlgebra

namespace GSpinGGP

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section FlagLie

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V] {Q : QuadraticForm K V}

/-- **`Ad n` is trivial on `𝔭_F / 𝔫_F`** for `n ∈ N_F`: `n Y n⁻¹ − Y ∈ 𝔫_F` for `Y ∈ 𝔭_F ∩ so(V)`.
On `V_{≥w}`, `ad(n Y n⁻¹) = P(n) ad(Y) P(n)⁻¹` and `P(n)^{±1} − 1` raise the weight. -/
theorem conj_sub_mem_flagUnipLie {F : IsotropicFlag Q} {n : GSpin Q} (hn : n ∈ flagUnip F)
    {Y : CliffordAlgebra Q} (hY : Y ∈ flagStabLie Q F) (hY0 : Y ∈ soSub Q) :
    ((n : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * Y *
      (((n : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) - Y ∈
        flagUnipLie Q F := by
  refine ⟨(soSub Q).sub_mem (conj_mem_soSub n hY0) hY0, fun w v hv => ?_⟩
  have hnSO : n ∈ flagUnipSO F := ⟨hn.1, hn.2.1, hn.2.2.1⟩
  have hniSO : n⁻¹ ∈ flagUnipSO F := (flagUnipSO F).inv_mem hnSO
  rw [map_sub, LinearMap.sub_apply, adV_conj n hY.1]
  -- `P(n⁻¹) v = v + r` and `P(n) u = u + r'` with `r, r'` of weight `w + 1`
  set r := specP Q n⁻¹ v - v with hr
  have hr1 : r ∈ flagWt F (w + 1) := F.specP_sub_mem_flagWt hniSO w v hv
  have hAv : adV Q Y v ∈ flagWt F w := hY.2 w v hv
  have hAr : adV Q Y r ∈ flagWt F (w + 1) := hY.2 (w + 1) r hr1
  have e1 : specP Q n⁻¹ v = v + r := by rw [hr]; abel
  rw [e1, map_add, map_add]
  have h1 : specP Q n (adV Q Y v) - adV Q Y v ∈ flagWt F (w + 1) :=
    F.specP_sub_mem_flagWt hnSO w _ hAv
  have h2 : specP Q n (adV Q Y r) ∈ flagWt F (w + 1) :=
    flagStab_mapsTo_flagWt hn.1 (w + 1) hAr
  have e2 : specP Q n (adV Q Y v) + specP Q n (adV Q Y r) - adV Q Y v =
      (specP Q n (adV Q Y v) - adV Q Y v) + specP Q n (adV Q Y r) := by abel
  rw [e2]
  exact add_mem h1 h2

end FlagLie

namespace GGPData

section Lie

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- The image of `X ∈ gspin(W)` in `C(V)` preserves the flag `Z_•` (it kills `Z = Wᗮ`). -/
theorem map_inl_mem_flagStabLie {X : CliffordAlgebra d.QW} (hX : X ∈ gspin d.QW) :
    CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) X ∈ flagStabLie d.QV d.flag := by
  rw [mem_flagStabLie_iff_sub]
  refine ⟨map_mem_gspin_of_isNondeg _ d.nondeg hX, fun i v hv => ?_⟩
  have hv1 : v.1 = 0 := (d.span_flag_le _ hv).1
  have hu : ∀ w', QuadraticMap.polar d.QV (QuadraticMap.Isometry.inl d.QW d.QZ w') v = 0 := by
    intro w'
    obtain ⟨v1, v2⟩ := v
    simp only at hv1
    subst hv1
    simp
  have := adV_map_apply (QuadraticMap.Isometry.inl d.QW d.QZ) hX 0 hu
  rw [map_zero, zero_add, map_zero, map_zero] at this
  rw [this]
  exact zero_mem _

/-- The `V`-component of `diagLie X` is in `𝔭_F` for `X ∈ gspin(W)`. -/
theorem diagLie_snd_mem_flagStabLie {X : CliffordAlgebra d.QW} (hX : X ∈ gspin d.QW) :
    (d.diagLie X).2 ∈ flagStabLie d.QV d.flag :=
  d.map_inl_mem_flagStabLie hX

/-- **`𝔥⁰ = so(W) ⊕ 𝔫` is a Lie subalgebra** (Thesis §5.2): the carrier is `lieH0`.  For
`X_V = φ X_W + n_X`, `Y_V = φ Y_W + n_Y` (`φ : C(W) → C(V)`, `n_X, n_Y ∈ 𝔫`),
`[X, Y]_V − φ [X, Y]_W = [φ X_W, n_Y] − [φ Y_W, n_X] + [n_X, n_Y] ∈ 𝔫`, as `𝔫` is an ideal of
`𝔭` and `φ(so(W)) ⊆ 𝔭`. -/
def lieHZero : LieSubalgebra F d.ambient :=
  { d.lieH0 with
    lie_mem' := fun {X Y} hX hY => by
      rw [Ring.lie_def]
      refine ⟨d.lie0_lie_mem hX.1 hY.1, ?_⟩
      set φ := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
      have hφ : ∀ Z : CliffordAlgebra d.QW, (d.diagLie Z).2 = φ Z := fun _ => rfl
      set nX := X.2 - (d.diagLie X.1).2 with hnX
      set nY := Y.2 - (d.diagLie Y.1).2 with hnY
      have hX2 : X.2 = φ X.1 + nX := by rw [hnX, hφ]; abel
      have hY2 : Y.2 = φ Y.1 + nY := by rw [hnY, hφ]; abel
      have hSX := d.map_inl_mem_flagStabLie hX.1.1.1
      have hSY := d.map_inl_mem_flagStabLie hY.1.1.1
      have h1 : ⁅φ X.1, nY⁆ ∈ flagUnipLie d.QV d.flag := lie_mem_flagUnipLie hSX hY.2
      have h2 : ⁅φ Y.1, nX⁆ ∈ flagUnipLie d.QV d.flag := lie_mem_flagUnipLie hSY hX.2
      have h3 : ⁅nX, nY⁆ ∈ flagUnipLie d.QV d.flag := (flagUnipLie d.QV d.flag).lie_mem hX.2 hY.2
      have e : (X * Y - Y * X).2 - (d.diagLie (X * Y - Y * X).1).2 =
          ⁅φ X.1, nY⁆ - ⁅φ Y.1, nX⁆ + ⁅nX, nY⁆ := by
        rw [hφ]
        simp only [Prod.snd_sub, Prod.snd_mul, Prod.fst_sub, Prod.fst_mul, map_sub, map_mul,
          Ring.lie_def]
        rw [hX2, hY2]
        noncomm_ring
      change _ ∈ lieFlagUnip d.flag
      rw [e]
      exact add_mem (sub_mem h1 h2) h3 }

@[simp] theorem lieHZero_toSubmodule : d.lieHZero.toSubmodule = d.lieH0 := rfl

theorem mem_lieHZero {X : d.ambient} : X ∈ d.lieHZero ↔ X ∈ d.lieH0 := Iff.rfl

/-- `𝔥⁰ ⊆ 𝔤`. -/
theorem lieHZero_le_lie : d.lieHZero ≤ d.lie :=
  fun X hX => d.lie0_le_lie (d.lieH0_le_lie0 (show X ∈ d.lieH0 from hX))

/-- **`𝔥⁰` is `Ad(H(F))`-stable.**  For `h = diag(a) · (1, n)` (`a = h_W`, `n ∈ N`):
`(Ad h X)_V − φ (Ad h X)_W = Ad(incl a) (Ad n X_V − φ X_W)` and
`Ad n X_V − φ X_W = (Ad n (φ X_W) − φ X_W) + Ad n (n_X)` (`conj_sub_mem_flagUnipLie`,
`conj_mem_flagUnipLie`). -/
theorem conj_mem_lieH0 (h : ↥d.H) {X : d.ambient} (hX : X ∈ d.lieH0) :
    ((d.hUnit h : d.ambientˣ) : d.ambient) * X * (((d.hUnit h)⁻¹ : d.ambientˣ) : d.ambient) ∈
      d.lieH0 := by
  refine ⟨d.conj_mem_lie0 (h : ↥d.G) hX.1, ?_⟩
  set a := d.fst (h : ↥d.G)
  set n := d.nPart (h : ↥d.G) with hn_def
  have hn : n ∈ d.N := h.2
  have hsnd : d.snd (h : ↥d.G) = d.incl a * n := by rw [hn_def, nPart, mul_inv_cancel_left]
  set φ := CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
  have hφ : ∀ Z : CliffordAlgebra d.QW, (d.diagLie Z).2 = φ Z := fun _ => rfl
  have hincl : ∀ b : ↥(GSpin d.QW), (((d.incl b : ↥(GSpin d.QV)) : (CliffordAlgebra d.QV)ˣ) :
      CliffordAlgebra d.QV) = φ ((b : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    fun b => GSpin.coe_map _ _ b
  -- the components of `Ad h X`
  change ((d.snd (h : ↥d.G) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) * X.2 *
      (((d.snd (h : ↥d.G))⁻¹ : ↥(GSpin d.QV)) : CliffordAlgebra d.QV) -
    φ (((a : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * X.1 *
      (((a⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) ∈
        lieFlagUnip d.flag
  set nX := X.2 - (d.diagLie X.1).2 with hnX
  have hX2 : X.2 = φ X.1 + nX := by rw [hnX, hφ]; abel
  have hSX := d.map_inl_mem_flagStabLie hX.1.1.1
  have hX10 : φ X.1 ∈ soSub d.QV := map_mem_soSub d.nondeg _ hX.1.1
  set c : CliffordAlgebra d.QV := ((n : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) * X.2 *
    (((n : (CliffordAlgebra d.QV)ˣ)⁻¹ : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) - φ X.1
    with hc_def
  have hc : c ∈ flagUnipLie d.QV d.flag := by
    have e : c = (((n : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) * φ X.1 *
        (((n : (CliffordAlgebra d.QV)ˣ)⁻¹ : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) -
          φ X.1) +
        ((n : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) * nX *
          (((n : (CliffordAlgebra d.QV)ˣ)⁻¹ : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) := by
      rw [hc_def, hX2]; noncomm_ring
    rw [e]
    exact add_mem (conj_sub_mem_flagUnipLie hn hSX hX10)
      (conj_mem_flagUnipLie (flagUnip_le_flagStab _ hn) hX.2)
  have hc' := conj_mem_flagUnipLie (d.incl_mem_flagStab a) hc
  have e : ((d.snd (h : ↥d.G) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) * X.2 *
      (((d.snd (h : ↥d.G))⁻¹ : ↥(GSpin d.QV)) : CliffordAlgebra d.QV) -
    φ (((a : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * X.1 *
      (((a⁻¹ : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) =
      (((d.incl a : ↥(GSpin d.QV)) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) * c *
        ((((d.incl a : ↥(GSpin d.QV)) : (CliffordAlgebra d.QV)ˣ)⁻¹ : (CliffordAlgebra d.QV)ˣ) :
          CliffordAlgebra d.QV) := by
    rw [hsnd, hc_def, map_mul, map_mul, ← hincl a, ← hincl a⁻¹, map_inv]
    simp only [mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
    noncomm_ring
  rw [e]
  exact hc'

/-- `conj_mem_lieH0` in the form used by `descentJac`. -/
theorem conjAd_mem_lieHZero (h : ↥d.H) :
    ∀ X ∈ d.lieHZero.toSubmodule, conjAd F (d.hUnit h) X ∈ d.lieHZero.toSubmodule :=
  fun _ hX => d.conj_mem_lieH0 h hX

/-- **`𝔥 = 𝔥⁰ ⊕ F·(1, 1)`**, the Lie algebra of `H` (`𝔥⁰ = Lie(H/A_{G,H})`, `lieH0`, and
`F·(1, 1) = Lie(A_{G,H})`), as a Lie subalgebra of `C(W) × C(V)`: `(1, 1)` is central, so
`[X + a, Y + b] = [X, Y]`. -/
def lieH : LieSubalgebra F d.ambient :=
  { d.lieH0 ⊔ Submodule.span F {(1 : d.ambient)} with
    lie_mem' := fun {X Y} hX hY => by
      obtain ⟨X0, hX0, X1, hX1, rfl⟩ := Submodule.mem_sup.1 hX
      obtain ⟨Y0, hY0, Y1, hY1, rfl⟩ := Submodule.mem_sup.1 hY
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hX1
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hY1
      have h1 : ∀ z : d.ambient, ⁅z, (1 : d.ambient)⁆ = 0 := fun z => by
        rw [Ring.lie_def, mul_one, one_mul, sub_self]
      have h1' : ∀ z : d.ambient, ⁅(1 : d.ambient), z⁆ = 0 := fun z => by
        rw [Ring.lie_def, mul_one, one_mul, sub_self]
      have e : ⁅X0 + a • (1 : d.ambient), Y0 + b • (1 : d.ambient)⁆ = ⁅X0, Y0⁆ := by
        simp only [add_lie, lie_add, lie_smul, smul_lie, h1, h1', smul_zero, add_zero]
      rw [e]
      exact Submodule.mem_sup_left (d.lieHZero.lie_mem hX0 hY0) }

@[simp] theorem lieH_toSubmodule :
    d.lieH.toSubmodule = d.lieH0 ⊔ Submodule.span F {(1 : d.ambient)} := rfl

theorem mem_lieH {X : d.ambient} :
    X ∈ d.lieH ↔ X ∈ d.lieH0 ⊔ Submodule.span F {(1 : d.ambient)} := Iff.rfl

theorem lieHZero_le_lieH : d.lieHZero ≤ d.lieH :=
  fun _ hX => Submodule.mem_sup_left (show _ ∈ d.lieH0 from hX)

/-- `𝔥 ⊆ 𝔤`. -/
theorem lieH_le_lie : d.lieH ≤ d.lie := by
  intro X hX
  obtain ⟨X0, hX0, X1, hX1, rfl⟩ := Submodule.mem_sup.1 (d.mem_lieH.1 hX)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hX1
  have h1 : (1 : d.ambient) ∈ d.lie := ⟨one_mem_gspin _, one_mem_gspin _⟩
  exact d.lie.add_mem (d.lieHZero_le_lie hX0) (d.lie.smul_mem a h1)

/-- `𝔥⁰ ∩ F·(1, 1) = 0`. -/
theorem disjoint_lieH0_span_one :
    Disjoint d.lieH0 (Submodule.span F {(1 : d.ambient)}) := by
  rw [Submodule.disjoint_def]
  intro X hX hX1
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hX1
  have ha : algebraMap F d.ambient a ∈ d.lie0 := by
    rw [Algebra.algebraMap_eq_smul_one]; exact d.lieH0_le_lie0 hX
  have : a = 0 := eq_zero_of_algebraMap_mem_soSub (Q := d.QW) ha.1
  rw [this, zero_smul]

/-- **`𝔥` is `Ad(H(F))`-stable** (`conj_mem_lieH0`; `Ad h` fixes `(1, 1)`). -/
theorem conjAd_mem_lieH (h : ↥d.H) :
    ∀ X ∈ d.lieH.toSubmodule, conjAd F (d.hUnit h) X ∈ d.lieH.toSubmodule := by
  intro X hX
  obtain ⟨X0, hX0, X1, hX1, rfl⟩ := Submodule.mem_sup.1 hX
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hX1
  rw [map_add, map_smul, map_one]
  exact Submodule.add_mem_sup (d.conjAd_mem_lieHZero h X0 hX0)
    (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _))

/-- The `W`-component of `g ∈ G(F)` in `C(W) × C(V)`. -/
theorem coe_fst_eq (g : ↥d.G) :
    ((g : d.ambientˣ) : d.ambient).1 = ((d.fst g : (CliffordAlgebra d.QW)ˣ) :
      CliffordAlgebra d.QW) := rfl

theorem coe_inv_fst_eq (g : ↥d.G) :
    (((g : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient).1 =
      (((d.fst g)⁻¹ : ↥(GSpin d.QW)) : CliffordAlgebra d.QW) := rfl

/-- The scalar `(t, t)` of `A_{G,H}(F)` is central in `C(W) × C(V)`. -/
theorem diag_scalarGSpin_commute (t : Fˣ) (a : d.ambient) :
    (((d.diag (scalarGSpin d.QW t) : ↥d.G) : d.ambientˣ) : d.ambient) * a =
      a * (((d.diag (scalarGSpin d.QW t) : ↥d.G) : d.ambientˣ) : d.ambient) := by
  have h1 : (((d.diag (scalarGSpin d.QW t) : ↥d.G) : d.ambientˣ) : d.ambient) =
      algebraMap F d.ambient t := by
    refine Prod.ext rfl ?_
    change (((d.incl (scalarGSpin d.QW t) : ↥(GSpin d.QV)) : (CliffordAlgebra d.QV)ˣ) :
      CliffordAlgebra d.QV) = _
    rw [incl_scalarGSpin]
    rfl
  rw [h1, Algebra.commutes]

variable {d} {x : ↥(GSpin d.QW)}

/-- **`η^G_{diag x}(y) ≠ 0` on the descent domain** `Ω = A_{G,H}(F) · (Ω_x ∩ H(F))`, if
`η^G_{diag x} ≠ 0` on `Ω_x` (as for a `G`-good `Ω_x`): `η` is unchanged by central
translation. -/
theorem descentJac_lie_ne_zero_of_mem_descentDomainH {Ωx : Set ↥d.G}
    (hη : ∀ z ∈ Ωx, descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (z : d.ambientˣ) ≠ 0)
    {y : ↥d.H} (hy : y ∈ d.descentDomainH Ωx) :
    descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (d.hUnit y) ≠ 0 := by
  obtain ⟨c, hc, z, ⟨hz, -⟩, e⟩ := hy
  obtain ⟨t, rfl⟩ := exists_eq_diag_scalar_of_mem_AGH hc
  have hy' : d.hUnit y = ((d.diag (scalarGSpin d.QW t) : ↥d.G) : d.ambientˣ) *
      (z : d.ambientˣ) := by
    simp only [hUnit, e, Subgroup.coe_mul]
  rw [hy', descentJac_central_mul_ne_zero_iff (d.diag_scalarGSpin_commute t)]
  exact hη z hz

/-- **`η^{H̄}_{x̄}(y) ≠ 0` on the descent domain**: `η^{H̄}_{x̄}(y) = |det(1 − Ad y)|_{𝔥⁰/𝔥⁰_x}|`
(`𝔥⁰ = Lie(H/A_{G,H})`, `lieHZero`) is nonzero where `η^G_{diag x}(y)` is, since
`𝔥⁰ ⊆ 𝔤` is `Ad y`-stable (`descentJac_ne_zero_of_le`). -/
theorem descentJac_lieHZero_ne_zero_of_mem_descentDomainH {Ωx : Set ↥d.G}
    (hη : ∀ z ∈ Ωx, descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (z : d.ambientˣ) ≠ 0)
    {y : ↥d.H} (hy : y ∈ d.descentDomainH Ωx) :
    descentJac d.lieHZero (d.hUnit (d.diagH x)) (d.hUnit y) ≠ 0 :=
  descentJac_ne_zero_of_le d.lieHZero_le_lie (d.conjAd_mem_lieHZero y)
    (descentJac_lie_ne_zero_of_mem_descentDomainH hη hy)

/-- **`η^{GSpin(W)}_x(y_W) ≠ 0` from `η^G_{diag x}(y) ≠ 0`**: apply the injectivity of
`1 − Ad y` on `𝔤/𝔤_{diag x}` to `(Y, 0) ∈ 𝔤`, `Y ∈ gspin(W)`. -/
theorem descentJac_gspin_fst_ne_zero {y : ↥d.G}
    (h : descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (y : d.ambientˣ) ≠ 0) :
    descentJac (gspin d.QW) (x : (CliffordAlgebra d.QW)ˣ)
      (d.fst y : (CliffordAlgebra d.QW)ˣ) ≠ 0 := by
  obtain ⟨hAd, hxy⟩ := descentJac_ne_zero_imp h
  rw [descentJac_ne_zero_iff hAd hxy] at h
  have hAdW : ∀ X ∈ (gspin d.QW).toSubmodule,
      conjAd F ((d.fst y : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) X ∈
        (gspin d.QW).toSubmodule := fun X hX => conj_mem_gspin d.QW (d.fst y) hX
  have hxyW : Commute (((d.fst y : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :
      CliffordAlgebra d.QW) ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    congrArg Prod.fst hxy.eq
  rw [descentJac_ne_zero_iff hAdW hxyW]
  intro Y hY hZ
  have hY' : ((Y, 0) : d.ambient) ∈ d.lie := ⟨hY, (gspin d.QV).zero_mem⟩
  have := h (Y, 0) hY' (Prod.ext hZ (by simp))
  exact congrArg Prod.fst this

/-- **`η^{GSpin(W)}_x(y_W) ≠ 0` on the descent domain**: the Jacobian condition of the image
of `Ω` in the reductive quotient `GSpin(W)` (modulo scalars, `SO(W)`; the centre `F·1` of
`gspin(W)` lies in every centralizer). -/
theorem descentJac_gspin_ne_zero_of_mem_descentDomainH {Ωx : Set ↥d.G}
    (hη : ∀ z ∈ Ωx, descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (z : d.ambientˣ) ≠ 0)
    {y : ↥d.H} (hy : y ∈ d.descentDomainH Ωx) :
    descentJac (gspin d.QW) (x : (CliffordAlgebra d.QW)ˣ)
      (d.fst (y : ↥d.G) : (CliffordAlgebra d.QW)ˣ) ≠ 0 :=
  descentJac_gspin_fst_ne_zero (descentJac_lie_ne_zero_of_mem_descentDomainH hη hy)

/-- **`η^{H}_{x}(y) ≠ 0 ↔ η^{H̄}_{x̄}(y) ≠ 0`** for `y ∈ H(F)`: the central direction
`F·(1, 1)` lies in every centralizer and is fixed by `Ad y`, so `1 − Ad y` is injective on
`𝔥/𝔥_x` iff it is on `𝔥⁰/𝔥⁰_x`. -/
theorem descentJac_lieH_ne_zero_iff (y : ↥d.H) :
    descentJac d.lieH (d.hUnit (d.diagH x)) (d.hUnit y) ≠ 0 ↔
      descentJac d.lieHZero (d.hUnit (d.diagH x)) (d.hUnit y) ≠ 0 := by
  constructor
  · intro h0
    obtain ⟨-, hxy⟩ := descentJac_ne_zero_imp h0
    rw [descentJac_ne_zero_iff (d.conjAd_mem_lieH y) hxy] at h0
    rw [descentJac_ne_zero_iff (d.conjAd_mem_lieHZero y) hxy]
    exact fun Y hY => h0 Y (d.lieHZero_le_lieH hY)
  · intro h0
    obtain ⟨-, hxy⟩ := descentJac_ne_zero_imp h0
    rw [descentJac_ne_zero_iff (d.conjAd_mem_lieHZero y) hxy] at h0
    rw [descentJac_ne_zero_iff (d.conjAd_mem_lieH y) hxy]
    intro Y hY hc
    obtain ⟨Y0, hY0, Y1, hY1, rfl⟩ := Submodule.mem_sup.1 (d.mem_lieH.1 hY)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hY1
    set u : d.ambientˣ := d.hUnit y
    have e : Y0 + a • (1 : d.ambient) - (u : d.ambient) * (Y0 + a • 1) * ((u⁻¹ : d.ambientˣ) :
        d.ambient) = Y0 - (u : d.ambient) * Y0 * ((u⁻¹ : d.ambientˣ) : d.ambient) := by
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, Units.mul_inv]
      abel
    rw [e] at hc
    rw [mul_add, add_mul, h0 Y0 hY0 hc, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- **`η^H_x(y) ≠ 0` on the descent domain** (`descentJac_lieHZero_ne_zero_of_mem_descentDomainH`
and `descentJac_lieH_ne_zero_iff`). -/
theorem descentJac_lieH_ne_zero_of_mem_descentDomainH {Ωx : Set ↥d.G}
    (hη : ∀ z ∈ Ωx, descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (z : d.ambientˣ) ≠ 0)
    {y : ↥d.H} (hy : y ∈ d.descentDomainH Ωx) :
    descentJac d.lieH (d.hUnit (d.diagH x)) (d.hUnit y) ≠ 0 :=
  (descentJac_lieH_ne_zero_iff y).2 (descentJac_lieHZero_ne_zero_of_mem_descentDomainH hη hy)

end Lie

end GGPData

end GSpinGGP
