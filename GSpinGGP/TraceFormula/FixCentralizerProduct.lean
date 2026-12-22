/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.FixCentralSummand
import GSpinGGP.Foundations.JordanSum
import GSpinGGP.Foundations.LieIdealSum
import GSpinGGP.TraceFormula.LieTransfer

/-!
# The centralizer at `g = fixEmbed(h') · diag u` as a sum of two commuting ideals

Let `x ∈ GSpin(W)(F)` be semisimple with `W'_x` nondegenerate, `d' = d.restrictFix x hx`,
`Φ : C(W'_x) × C(V'_x) → C(W) × C(V)` the algebra map induced by the inclusions, `h' ∈ G'(F)`
semisimple, `u ∈ T_x` semisimple with `W'_u = W'_x`, `g = fixEmbed(h') · diag u` and `G_g ⊆ G_x`.
Here `u` need not be regular in its torus (`u ∉ Γ(G,H)` is allowed). Put `𝔥 = 𝔤_g`,
`𝔪₁ = Φ(𝔤'_{h'})` and `𝔪₂ = 𝔥 ∩ 𝔪₁^⊥` (trace form).

* `lieMapFixAmb`: `𝔪₁ = Φ(𝔤'_{h'})` as a Lie subalgebra of `d.ambient`.
* `lieOrthFixAmb`: the Lie subalgebra of elements of `𝔥 ∩ 𝔪₁^⊥` commuting with the image of `Φ`;
  `mem_lieOrthFixAmb_iff`: under the hypotheses above it is all of `𝔥 ∩ 𝔪₁^⊥`
  (`commute_fixAmb_of_mem_inf_orthogonal`).
* `exists_isRegularSS_lieCentralizer`, `nonempty_isRegularSS_lieCentralizer`: `𝔤_x` has a regular
  semisimple element for every semisimple `x`.
* `exists_jordan_lie`: Jordan decomposition inside `𝔤 = gspin(W) × gspin(V)`, with parts commuting
  with everything the element commutes with.
* `isIdealSum_fixAmb`: `(G_g, 𝔥, 𝔪₁, 𝔪₂)` is an `IsIdealSum`: `𝔥 = 𝔪₁ ⊕ 𝔪₂`, the summands
  commute, are `G_g`-stable, `G_g` acts on them independently (every element of `G_g` is
  `fixEmbed(a') · s` with `s` commuting with the image of `Φ`), and nilpotency splits
  (both summands are closed under Jordan parts, `isNilpotent_of_isNilpotent_add_of_jordan`).
* `isSS_comp_fixAmb`: semisimplicity splits along `𝔪₁ ⊕ 𝔪₂` (`isSS_of_isSS_add_of_jordan`).
* `bilin_orth_fixAmb`, `restrictForm_lieOrthFixAmb_nondegenerate`: `𝔪₁ ⊥ 𝔪₂`, and the trace form is
  nondegenerate on `𝔪₂`.
* `forall_bilin_orth_fixAmb`, `forall_isSS_comp_fixAmb`,
  `exists_isOrbitMeasure_isJHat_lieMapFixAmb`, `eventually_conj_eq_orbitMap_lieCentralizer`: the
  inputs of the orbit-measure and `ĵ` product formulas for `IsIdealSum`, stated for
  `lieMapFixAmb`.

For `u ∈ Γ(G,H)` the summand `𝔪₂` is central in `𝔥` (`centralSummand_fixAmb`); for general
semisimple `u` it is a Lie algebra in its own right, acting on `(W'_x)^⊥` (Thesis §12.1;
Beuzart-Plessis, Astérisque 418, §11.2: the centralizer of a semisimple element of the descended
group is a product).
-/

open CliffordAlgebra Topology

namespace GSpinGGP

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section Units

variable {A : Type*} [Monoid A]

/-- Conjugation by `p q` is conjugation by `p` on an element commuting with `q`. -/
theorem units_conj_mul_eq_left (p q : Aˣ) {Y : A} (h : Commute (q : A) Y) :
    ((p * q : Aˣ) : A) * Y * (((p * q)⁻¹ : Aˣ) : A) = (p : A) * Y * ((p⁻¹ : Aˣ) : A) := by
  have e : (q : A) * Y * ((q⁻¹ : Aˣ) : A) = Y := by
    rw [h.eq, mul_assoc, Units.mul_inv, mul_one]
  rw [mul_inv_rev, Units.val_mul, Units.val_mul]
  calc (p : A) * q * Y * (((q⁻¹ : Aˣ) : A) * ((p⁻¹ : Aˣ) : A))
      = (p : A) * ((q : A) * Y * ((q⁻¹ : Aˣ) : A)) * ((p⁻¹ : Aˣ) : A) := by simp only [mul_assoc]
    _ = (p : A) * Y * ((p⁻¹ : Aˣ) : A) := by rw [e]

/-- Conjugation by `p q` is conjugation by `q` when `p` commutes with `q Y q⁻¹`. -/
theorem units_conj_mul_eq_right (p q : Aˣ) {Y : A}
    (h : Commute (p : A) ((q : A) * Y * ((q⁻¹ : Aˣ) : A))) :
    ((p * q : Aˣ) : A) * Y * (((p * q)⁻¹ : Aˣ) : A) = (q : A) * Y * ((q⁻¹ : Aˣ) : A) := by
  have e : ((p * q : Aˣ) : A) * Y * (((p * q)⁻¹ : Aˣ) : A) =
      (p : A) * ((q : A) * Y * ((q⁻¹ : Aˣ) : A)) * ((p⁻¹ : Aˣ) : A) := by
    rw [mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mul_assoc]
  rw [e, h.eq, mul_assoc, Units.mul_inv, mul_one]

end Units

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **Jordan decomposition in `𝔤 = gspin(W) × gspin(V)`**: `X = s + n` with `s, n ∈ 𝔤`, `s`
semisimple, `n` nilpotent, and `s`, `n` commuting with every element commuting with `X` (on each
factor they lie in `F[X]`, `exists_jordan_gspin`). -/
theorem exists_jordan_lie (d : GGPData F) {X : d.ambient} (hX : X ∈ d.lie) :
    ∃ s ∈ d.lie, ∃ n ∈ d.lie, IsSS F s ∧ IsNilpotent n ∧ X = s + n ∧
      ∀ y : d.ambient, Commute X y → Commute s y ∧ Commute n y := by
  obtain ⟨s₁, -, n₁, hn₁, hss₁, hnil₁, e₁, hs₁g, hn₁g⟩ := exists_jordan_gspin (F := F) hX.1
  obtain ⟨s₂, -, n₂, hn₂, hss₂, hnil₂, e₂, hs₂g, hn₂g⟩ := exists_jordan_gspin (F := F) hX.2
  have hX' : X = (s₁, s₂) + (n₁, n₂) := Prod.ext e₁ e₂
  have hcn : ∀ y : d.ambient, Commute X y → Commute ((n₁, n₂) : d.ambient) y := fun y hy =>
    Prod.ext (Algebra.commute_of_mem_adjoin_singleton_of_commute hn₁
        (congrArg Prod.fst hy.symm.eq)).symm.eq
      (Algebra.commute_of_mem_adjoin_singleton_of_commute hn₂
        (congrArg Prod.snd hy.symm.eq)).symm.eq
  refine ⟨(s₁, s₂), ⟨hs₁g, hs₂g⟩, (n₁, n₂), ⟨hn₁g, hn₂g⟩, isSS_prod hss₁ hss₂,
    isNilpotent_prod_iff.mpr ⟨hnil₁, hnil₂⟩, hX', fun y hy => ⟨?_, hcn y hy⟩⟩
  have hsX : ((s₁, s₂) : d.ambient) = X - (n₁, n₂) := by rw [hX', add_sub_cancel_right]
  rw [hsX]
  exact hy.sub_left (hcn y hy)

/-- **The image of a centralizer `𝔤_t` under an algebra map `Φ` is closed under Jordan parts**
(`exists_jordan_lie`: the parts of `Y ∈ 𝔤_t` commute with `t`). -/
theorem exists_jordan_map_lieCentralizer (d : GGPData F) (t : d.ambient) {A : Type*} [Ring A]
    [Algebra F A] (Φ : d.ambient →ₐ[F] A) {a : A}
    (ha : a ∈ (lieCentralizer d.lie t).map Φ.toLieHom) :
    ∃ s ∈ (lieCentralizer d.lie t).map Φ.toLieHom, ∃ n ∈ (lieCentralizer d.lie t).map Φ.toLieHom,
      IsSS F s ∧ IsNilpotent n ∧ Commute s n ∧ a = s + n := by
  obtain ⟨Y, hY, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp ha
  obtain ⟨hYl, hYt⟩ := mem_lieCentralizer.mp hY
  obtain ⟨s, hs, n, hn, hss, hnil, rfl, hsn⟩ := d.exists_jordan_lie hYl
  have hst := hsn _ (show Commute (s + n) _ from hYt.symm)
  have hcsn : Commute s n := by
    have := (hsn _ (Commute.refl (s + n))).2.symm
    rw [show s = s + n - n by rw [add_sub_cancel_right]]
    exact this.sub_left (Commute.refl n)
  exact ⟨Φ s, (LieSubalgebra.mem_map _ _ _).mpr ⟨s, mem_lieCentralizer.mpr ⟨hs, hst.1.eq.symm⟩,
    rfl⟩, Φ n, (LieSubalgebra.mem_map _ _ _).mpr ⟨n, mem_lieCentralizer.mpr ⟨hn, hst.2.eq.symm⟩,
    rfl⟩, isSS_algHom _ hss, hnil.map _, hcsn.map _, map_add Φ _ _⟩

/-- **A `G`-domain at a semisimple `x` made of conjugates of `x e^Y`** (`waldspurger_goodNbhd`):
for `ω₀ ∈ 𝓝 0` there is an open and closed, conjugation-invariant `Ω ∋ x` in `G(F)`, compact
modulo conjugation, each of whose elements is `k (x z) k⁻¹` with `z` commuting with `x` and
`z = e^Y` for some `Y ∈ ω₀ ∩ 𝔤_x`. -/
theorem exists_isOpen_isClosed_forall_eq_conj_mul_expA (d : GGPData F) (x : ↥d.G)
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) {ω₀ : Set d.ambient}
    (hω₀ : ω₀ ∈ 𝓝 (0 : d.ambient)) :
    ∃ Ω : Set ↥d.G, IsOpen Ω ∧ IsClosed Ω ∧ (∀ y g : ↥d.G, g ∈ Ω → y * g * y⁻¹ ∈ Ω) ∧
      (∃ K : Set ↥d.G, IsCompact K ∧ ∀ g ∈ Ω, ∃ (y k : ↥d.G), k ∈ K ∧ g = y * k * y⁻¹) ∧
      x ∈ Ω ∧ ∀ r ∈ Ω, ∃ k z : ↥d.G, z * x = x * z ∧
      r = k * (x * z) * k⁻¹ ∧ ∃ Y ∈ ω₀, Y ∈ lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient) ∧
        ((z : d.ambientˣ) : d.ambient) = expA F Y := by
  obtain ⟨ω, E, Ω, hωlie, h0, -, -, -, -, hEc, -, -, ⟨e, he⟩, hΩo, hΩc, hΩinv, hΩeq, hK,
    hsmall⟩ := waldspurger_goodNbhd d x hx hω₀
  have h1E : (1 : ↥d.G) ∈ E := by
    have hv := he ⟨0, h0⟩
    rw [expA_zero_eq_one] at hv
    have h1 : ((e ⟨0, h0⟩ : ↥E) : ↥d.G) = 1 := Subtype.ext (Units.ext hv)
    exact h1 ▸ (e ⟨0, h0⟩).property
  refine ⟨Ω, hΩo, hΩc, hΩinv, hK, by rw [hΩeq]; exact ⟨1, 1, h1E, by group⟩, fun r hr => ?_⟩
  rw [hΩeq] at hr
  obtain ⟨y, z', hz'E, rfl⟩ := hr
  obtain ⟨X, hX⟩ := e.surjective ⟨z', hz'E⟩
  have hz'X : ((z' : d.ambientˣ) : d.ambient) = expA F (X : d.ambient) := by rw [← he X, hX]
  obtain ⟨h, hhx, Y, hY, hXeq⟩ := hsmall X X.property
  have hz'x : z' * x = x * z' := hEc z' hz'E
  have hxh : h * x * h⁻¹ = x := by rw [hhx, mul_assoc, mul_inv_cancel, mul_one]
  have hhx' : h⁻¹ * x = x * h⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hxh]
  refine ⟨y * h, h⁻¹ * z' * h, ?_, ?_, Y, hY, ?_, ?_⟩
  · calc h⁻¹ * z' * h * x = h⁻¹ * z' * x * h := by rw [mul_assoc (h⁻¹ * z'), hhx, ← mul_assoc]
      _ = h⁻¹ * x * z' * h := by rw [mul_assoc h⁻¹, hz'x, ← mul_assoc]
      _ = x * h⁻¹ * z' * h := by rw [hhx']
      _ = x * (h⁻¹ * z' * h) := by simp only [mul_assoc]
  · calc y * (x * z') * y⁻¹ = y * (h * x * h⁻¹ * z') * y⁻¹ := by rw [hxh]
      _ = y * h * (x * (h⁻¹ * z' * h)) * (y * h)⁻¹ := by group
  · have hmem : ((h⁻¹ : ↥d.G) : d.ambientˣ) ∈ grpCentralizer d.G ((x : d.ambientˣ)) :=
      Subgroup.mem_inf.mpr ⟨(h⁻¹).property, Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg (fun k : ↥d.G => (k : d.ambientˣ)) hhx')⟩
    have := conj_mem_lieCentralizer (fun k hk Z hZ => d.conj_mem_lie ⟨k, hk⟩ hZ) hmem
      (hωlie X.property)
    rwa [hXeq, show (((h⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient) *
        ((((h : ↥d.G) : d.ambientˣ) : d.ambient) * Y *
          ((((h : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient)) *
        ((((h⁻¹ : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) = Y by
      simp only [InvMemClass.coe_inv, inv_inv, ← mul_assoc, Units.inv_mul, one_mul]
      rw [mul_assoc, Units.inv_mul, mul_one]] at this
  · have hv : (((h⁻¹ * z' * h : ↥d.G) : d.ambientˣ) : d.ambient) =
        ((((h : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) *
          (((z' : ↥d.G) : d.ambientˣ) : d.ambient) * (((h : ↥d.G) : d.ambientˣ) : d.ambient) := by
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Units.val_mul]
    rw [hv, hz'X, hXeq, expA_units_conj]
    simp only [← mul_assoc, Units.inv_mul, one_mul]
    rw [mul_assoc, Units.inv_mul, mul_one]

/-- **A neighbourhood of a semisimple `x` made of conjugates of `x e^Y`** (`waldspurger_goodNbhd`):
for `ω₀ ∈ 𝓝 0` there is an open `Ω ∋ x` in `G(F)` each of whose elements is `k (x z) k⁻¹` with `z`
commuting with `x` and `z = e^Y` for some `Y ∈ ω₀ ∩ 𝔤_x`. -/
theorem exists_isOpen_forall_eq_conj_mul_expA (d : GGPData F) (x : ↥d.G)
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) {ω₀ : Set d.ambient}
    (hω₀ : ω₀ ∈ 𝓝 (0 : d.ambient)) :
    ∃ Ω : Set ↥d.G, IsOpen Ω ∧ x ∈ Ω ∧ ∀ r ∈ Ω, ∃ k z : ↥d.G, z * x = x * z ∧
      r = k * (x * z) * k⁻¹ ∧ ∃ Y ∈ ω₀, Y ∈ lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient) ∧
        ((z : d.ambientˣ) : d.ambient) = expA F Y :=
  let ⟨Ω, hΩo, _, _, _, hxΩ, h⟩ := exists_isOpen_isClosed_forall_eq_conj_mul_expA d x hx hω₀
  ⟨Ω, hΩo, hxΩ, h⟩

/-- **`𝔤_x` has a regular semisimple element** for `x ∈ G(F)` semisimple: by density of `G_reg(F)`
(`hc_regular_open_dense_conull`) some `k (x e^X) k⁻¹` with `X ∈ 𝔤_x` small
(`exists_isOpen_forall_eq_conj_mul_expA`) is regular; then `X` is semisimple (`e^X = x⁻¹ · x e^X`
is semisimple, `exists_nhds_isSS_of_isSS_expA`), and `(𝔤_x)_X ⊆ 𝔤_{x e^X}` is abelian. -/
theorem exists_isRegularSS_lieCentralizer (d : GGPData F) (x : ↥d.G)
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) :
    ∃ Y ∈ lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient),
      IsRegularSS (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) Y := by
  obtain ⟨ω₀, hω₀, hss₀⟩ := exists_nhds_isSS_of_isSS_expA F (A := d.ambient)
  obtain ⟨Ω, hΩo, hxΩ, hΩ⟩ := d.exists_isOpen_forall_eq_conj_mul_expA x hx hω₀
  obtain ⟨r, hrΩ, hr⟩ := (hc_regular_open_dense_conull d).2.1.inter_open_nonempty Ω hΩo ⟨x, hxΩ⟩
  have hr' : r ∈ regularSet d.G d.lie := (hcDisc_ne_zero_iff_mem_regularSet d r).mp hr
  obtain ⟨y, z, hzx', rfl, X, hXω, hXl, hzX⟩ := hΩ r hrΩ
  have hreg : x * z ∈ regularSet d.G d.lie := by
    have := conj_mem_regularSet d y⁻¹ _ hr'
    rwa [show y⁻¹ * (y * (x * z) * y⁻¹) * y⁻¹⁻¹ = x * z by group] at this
  have hzx : (((z : ↥d.G) : d.ambientˣ) : d.ambient) * ((x : d.ambientˣ) : d.ambient) =
      ((x : d.ambientˣ) : d.ambient) * (((z : ↥d.G) : d.ambientˣ) : d.ambient) :=
    congrArg (fun k : ↥d.G => ((k : d.ambientˣ) : d.ambient)) hzx'
  have hxz : (((x * z : ↥d.G) : d.ambientˣ) : d.ambient) =
      ((x : d.ambientˣ) : d.ambient) * (((z : ↥d.G) : d.ambientˣ) : d.ambient) := rfl
  -- `e^X = x⁻¹ · (x z)` is semisimple
  have hzss : IsSS F (((z : ↥d.G) : d.ambientˣ) : d.ambient) := by
    have hxzss : IsSS F (((x * z : ↥d.G) : d.ambientˣ) : d.ambient) := hreg.1
    rw [hxz] at hxzss
    have hc : Commute (((x : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient)
        (((x : d.ambientˣ) : d.ambient) * (((z : ↥d.G) : d.ambientˣ) : d.ambient)) :=
      ((Commute.refl _).mul_right hzx.symm).units_inv_left
    have := isSS_mul_of_commute hc (isSS_coe_inv hx) hxzss
    rwa [← mul_assoc, Units.inv_mul, one_mul] at this
  have hXss : IsSS F X := hss₀ X hXω (hzX ▸ hzss)
  refine ⟨X, hXl, hXss, ?_⟩
  -- `(𝔤_x)_X ⊆ 𝔤_{x e^X}`, which is abelian
  have hab := hreg.2
  have hsub : ∀ Z ∈ lieCentralizer (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))
      (X : d.ambient), Z ∈ lieCentralizer d.lie (((x * z : ↥d.G) : d.ambientˣ) : d.ambient) := by
    intro Z hZ
    obtain ⟨hZx, hZX⟩ := mem_lieCentralizer.mp hZ
    obtain ⟨hZl, hxZ⟩ := mem_lieCentralizer.mp hZx
    have hcz : Commute Z (((z : ↥d.G) : d.ambientˣ) : d.ambient) := by
      rw [hzX]; exact commute_expA_of_commute (show Commute (X : d.ambient) Z from hZX).symm
    refine mem_lieCentralizer.mpr ⟨hZl, ?_⟩
    rw [hxz, mul_assoc, ← hcz.eq, ← mul_assoc, hxZ, mul_assoc]
  refine ⟨fun a b => Subtype.ext ?_⟩
  have := congrArg Subtype.val
    (hab.trivial (⟨a, hsub a a.property⟩ : ↥(lieCentralizer d.lie _)) ⟨b, hsub b b.property⟩)
  exact this

/-- **Conjugates near `1` are chart points in `𝔤_g`** (`eventually_conj_eq_orbitMap` for
`(G_g, 𝔤_g)`), in the form of the hypothesis `hsurj` of the orbit-measure product formulas. -/
theorem eventually_conj_eq_orbitMap_lieCentralizer (d : GGPData F) (g : d.ambientˣ) :
    ∀ X : ↥(lieCentralizer d.lie (g : d.ambient)), ∀ C : Submodule F
      ↥(lieCentralizer d.lie (g : d.ambient)),
      IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥(lieCentralizer d.lie (g : d.ambient)) X)) →
      ∀ U ∈ 𝓝 (0 : d.ambient), ∀ᶠ k : ↥(grpCentralizer d.G g) in 𝓝 1, ∃ Y : ↥C,
        ((Y : ↥(lieCentralizer d.lie (g : d.ambient))) : d.ambient) ∈ U ∧
        ((k : d.ambientˣ) : d.ambient) * (X : d.ambient) *
            (((k : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) =
          orbitMap F (X : d.ambient)
            ((Y : ↥(lieCentralizer d.lie (g : d.ambient))) : d.ambient) := by
  have hexpG : ∀ᶠ Y in 𝓝 (0 : d.ambient), Y ∈ d.lie →
      ∃ g ∈ d.G, (g : d.ambient) = expA F Y := by
    filter_upwards [eventually_expA_mem_G d] with Y hY hYl
    obtain ⟨g, hg⟩ := hY hYl
    exact ⟨g, g.property, hg⟩
  have hlogG : ∀ᶠ Y in 𝓝 (0 : d.ambient), ∀ g ∈ d.G,
      (g : d.ambient) = expA F Y → Y ∈ d.lie := by
    filter_upwards [eventually_mem_lie_of_expA_mem d] with Y hY g hg hgY
    exact hY ⟨g, hg⟩ hgY
  exact fun X C hC U hU => eventually_conj_eq_orbitMap F
    (eventually_expA_mem_grpCentralizer hexpG g)
    (eventually_mem_lieCentralizer_of_expA_mem hlogG g) X C hC hU

variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

local notation "d'" => d.restrictFix x hx

set_option quotPrecheck false in
local notation "Φ" =>
  (CliffordAlgebra.map (GGPData.fixIsoW _ x)).prodMap (CliffordAlgebra.map (GGPData.fixIsoV _ hx))

/-- **The first summand `𝔪₁ = Φ(𝔤'_{h'})`**, as a Lie subalgebra of `d.ambient`. -/
noncomputable def lieMapFixAmb (h' : ↥(d').G) : LieSubalgebra F d.ambient :=
  (lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)).map (Φ).toLieHom

theorem mem_lieMapFixAmb (h' : ↥(d').G) {Y : d.ambient} :
    Y ∈ d.lieMapFixAmb hx h' ↔
      ∃ Y' ∈ lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient),
        (Φ).toLieHom Y' = Y :=
  LieSubalgebra.mem_map _ _ _

/-- `Φ(𝔤'_{h'})` is nondegenerate for the trace form (`restrictForm_map_fixAmb_nondegenerate`). -/
theorem restrictForm_lieMapFixAmb_nondegenerate (h' : ↥(d').G)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) :
    (restrictForm (d.lieMapFixAmb hx h') d.bilin).Nondegenerate :=
  d.restrictForm_map_fixAmb_nondegenerate hx h' hss

/-- **`G_g` preserves `Φ(𝔤'_{h'})`** (`conj_mem_map_lieCentralizer_fixAmb`). -/
theorem conj_mem_lieMapFixAmb
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (h' : ↥(d').G)
    {u : ↥(GSpin d.QW)} (hfu : fixedSub u = fixedSub x)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    {g : d.ambientˣ} (hg : g ∈ grpCentralizer d.G
      ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
    {Y : d.ambient} (hY : Y ∈ d.lieMapFixAmb hx h') :
    (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈ d.lieMapFixAmb hx h' :=
  d.conj_mem_map_lieCentralizer_fixAmb hx hxss h' (u := u) hfu hcent hg hY

/-- **`𝔤'_{h'}` has a regular semisimple element** (`exists_isRegularSS_lieCentralizer` in `d'`). -/
theorem nonempty_isRegularSS_lieCentralizer (h' : ↥(d').G)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) :
    ({Y' : ↥(lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) |
      IsRegularSS (lieCentralizer (d').lie
        (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) (Y' : (d').ambient)}).Nonempty := by
  obtain ⟨Y, hY, hreg⟩ := exists_isRegularSS_lieCentralizer (d') h' hss
  exact ⟨⟨Y, hY⟩, hreg⟩

/-- **The second summand `𝔪₂`** at `g = fixEmbed(h') · diag u`: the elements of
`𝔤_g ∩ Φ(𝔤'_{h'})^⊥` (trace form) that commute with the image of `Φ`. Under the hypotheses of
`mem_lieOrthFixAmb_iff` the last condition is automatic, so `𝔪₂ = 𝔤_g ∩ Φ(𝔤'_{h'})^⊥`; it is
included so that `𝔪₂` is a Lie subalgebra without hypotheses (`[Z, Z']` is orthogonal to
`Φ(𝔤'_{h'})` by invariance of the trace form, since `Z'` commutes with `Φ(𝔤'_{h'})`). -/
noncomputable def lieOrthFixAmb (h' : ↥(d').G) (u : ↥(GSpin d.QW)) : LieSubalgebra F d.ambient where
  toSubmodule :=
    ((lieCentralizer d.lie
      (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)).toSubmodule ⊓
    d.bilin.orthogonal (d.lieMapFixAmb hx h').toSubmodule) ⊓
    (Subalgebra.centralizer F (Set.range Φ)).toSubmodule
  lie_mem' := by
    intro Z Z' hZ hZ'
    obtain ⟨⟨hZh, -⟩, hZc⟩ := hZ
    obtain ⟨⟨hZh', -⟩, hZc'⟩ := hZ'
    have hZc₁ : Z ∈ Subalgebra.centralizer F (Set.range Φ) := hZc
    have hZc₁' : Z' ∈ Subalgebra.centralizer F (Set.range Φ) := hZc'
    refine ⟨⟨(lieCentralizer d.lie _).lie_mem hZh hZh', ?_⟩, ?_⟩
    · intro m hm
      obtain ⟨Y, -, rfl⟩ := (d.mem_lieMapFixAmb hx h').mp hm
      have hc : (Φ).toLieHom Y * Z' = Z' * (Φ).toLieHom Y :=
        (Subalgebra.mem_centralizer_iff F).mp hZc₁' _ ⟨Y, rfl⟩
      change d.bilin _ ⁅Z, Z'⁆ = 0
      rw [ggp_bilin_symm, Ring.lie_def, bilin_lie_invariant, ← hc, sub_self, map_zero]
    · change ⁅Z, Z'⁆ ∈ Subalgebra.centralizer F (Set.range Φ)
      rw [Ring.lie_def]
      exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ hZc₁ hZc₁')
        (Subalgebra.mul_mem _ hZc₁' hZc₁)

/-- An element of `lieOrthFixAmb` commutes with the image of `Φ`. -/
theorem commute_fixAmb_of_mem_lieOrthFixAmb {h' : ↥(d').G} {u : ↥(GSpin d.QW)} {Z : d.ambient}
    (hZ : Z ∈ d.lieOrthFixAmb hx h' u) (b : (d').ambient) : Commute Z (Φ b) :=
  ((Subalgebra.mem_centralizer_iff F).mp hZ.2 _ ⟨b, rfl⟩).symm

/-- **`𝔪₂ = 𝔤_g ∩ Φ(𝔤'_{h'})^⊥`** for `u ∈ T_x`, `G_g ⊆ G_x`, `h'` semisimple: elements of the
right side commute with the image of `Φ` (`commute_fixAmb_of_mem_inf_orthogonal`). -/
theorem mem_lieOrthFixAmb_iff (h' : ↥(d').G) {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) {Z : d.ambient} :
    Z ∈ d.lieOrthFixAmb hx h' u ↔ Z ∈ (lieCentralizer d.lie
        (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)).toSubmodule ⊓
      d.bilin.orthogonal (d.lieMapFixAmb hx h').toSubmodule := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  change Z ∈ Subalgebra.centralizer F (Set.range Φ)
  rw [Subalgebra.mem_centralizer_iff]
  rintro _ ⟨b, rfl⟩
  have hZ' : Z ∈ (lieCentralizer d.lie
        (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)).toSubmodule ⊓
      d.bilin.orthogonal ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom).toSubmodule :=
    ⟨h.1, fun m hm => h.2 m ((d.mem_lieMapFixAmb hx h').mpr ((LieSubalgebra.mem_map _ _ _).mp hm))⟩
  exact (d.commute_fixAmb_of_mem_inf_orthogonal hx h' hu hcent hss hZ' b).symm.eq

/-- `𝔪₁ ⊥ 𝔪₂` for the trace form. -/
theorem bilin_orth_fixAmb (h' : ↥(d').G) (u : ↥(GSpin d.QW)) {a c : d.ambient}
    (ha : a ∈ d.lieMapFixAmb hx h')
    (hc : c ∈ d.lieOrthFixAmb hx h' u) : d.bilin a c = 0 ∧ d.bilin c a = 0 := by
  have h0 : d.bilin a c = 0 := hc.1.2 a ha
  exact ⟨h0, by rw [ggp_bilin_symm]; exact h0⟩

/-- **`𝔤_g = Φ(𝔤'_{h'}) ⊕ 𝔪₂`** (`toSubmodule_eq_inf_orthogonal_sup`). -/
theorem toSubmodule_lieCentralizer_eq_sup_fixAmb (h' : ↥(d').G) {u : ↥(GSpin d.QW)}
    (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) :
    (lieCentralizer d.lie
        (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)).toSubmodule =
      (d.lieMapFixAmb hx h').toSubmodule ⊔ (d.lieOrthFixAmb hx h' u).toSubmodule ∧
      Disjoint (d.lieMapFixAmb hx h').toSubmodule (d.lieOrthFixAmb hx h' u).toSubmodule := by
  have hle : d.lieMapFixAmb hx h' ≤ lieCentralizer d.lie
        (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) := fun m hm => by
    obtain ⟨Y, hY, rfl⟩ := (d.mem_lieMapFixAmb hx h').mp hm
    exact d.map_mem_lieCentralizer_fixEmbed_mul hx h' hfu hY
  obtain ⟨hsum, hdisj, -⟩ := toSubmodule_eq_inf_orthogonal_sup d.bilin_isRefl hle
    (d.restrictForm_lieMapFixAmb_nondegenerate hx h' hss)
  have he : (d.lieOrthFixAmb hx h' u).toSubmodule = (lieCentralizer d.lie
      (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)).toSubmodule ⊓
      d.bilin.orthogonal (d.lieMapFixAmb hx h').toSubmodule :=
    Submodule.ext fun Z => d.mem_lieOrthFixAmb_iff hx h' hu hcent hss
  rw [he, sup_comm]
  exact ⟨hsum, hdisj.symm⟩

/-- **`Φ(𝔤'_{h'})` is closed under Jordan parts** (`exists_jordan_map_lieCentralizer` in
`d'`). -/
theorem exists_jordan_map_fixAmb (h' : ↥(d').G) {a : d.ambient}
    (ha : a ∈ d.lieMapFixAmb hx h') :
    ∃ s ∈ d.lieMapFixAmb hx h',
      ∃ n ∈ d.lieMapFixAmb hx h',
      IsSS F s ∧ IsNilpotent n ∧ Commute s n ∧ a = s + n :=
  (d').exists_jordan_map_lieCentralizer _ (Φ) ha

/-- **`𝔪₂` is closed under Jordan parts**: the parts of `c ∈ 𝔪₂` (`exists_jordan_lie`) commute
with `g` and with the image of `Φ`, and the nilpotent part is orthogonal to `Φ(𝔤'_{h'})` (it
commutes with it, `bilin_eq_zero_of_commute_of_isNilpotent`). -/
theorem exists_jordan_lieOrthFixAmb (h' : ↥(d').G) (u : ↥(GSpin d.QW)) {c : d.ambient}
    (hc : c ∈ d.lieOrthFixAmb hx h' u) :
    ∃ s ∈ d.lieOrthFixAmb hx h' u, ∃ n ∈ d.lieOrthFixAmb hx h' u,
      IsSS F s ∧ IsNilpotent n ∧ Commute s n ∧ c = s + n := by
  have hcb := d.commute_fixAmb_of_mem_lieOrthFixAmb hx hc
  have hch := hc.1.1
  obtain ⟨hcl, hcg⟩ := mem_lieCentralizer.mp hch
  obtain ⟨s, -, n, hn, hss, hnil, rfl, hsn⟩ := d.exists_jordan_lie hcl
  have hnmem : n ∈ d.lieOrthFixAmb hx h' u := by
    refine ⟨⟨mem_lieCentralizer.mpr ⟨hn, (hsn _ (show Commute (s + n) _ from hcg.symm)).2.eq.symm⟩,
      fun m hm => ?_⟩, ?_⟩
    · obtain ⟨Y, -, rfl⟩ := (d.mem_lieMapFixAmb hx h').mp hm
      exact bilin_eq_zero_of_commute_of_isNilpotent d (hsn _ (hcb Y)).2.symm hnil
    · change n ∈ Subalgebra.centralizer F (Set.range Φ)
      rw [Subalgebra.mem_centralizer_iff]
      rintro _ ⟨b, rfl⟩
      exact (hsn _ (hcb b)).2.symm.eq
  have hsmem : s ∈ d.lieOrthFixAmb hx h' u := by
    have : s = s + n - n := by rw [add_sub_cancel_right]
    rw [this]
    exact (d.lieOrthFixAmb hx h' u).sub_mem hc hnmem
  have hcsn : Commute s n := by
    have := (hsn _ (Commute.refl (s + n))).2.symm
    rw [show s = s + n - n by rw [add_sub_cancel_right]]
    exact this.sub_left (Commute.refl n)
  exact ⟨s, hsmem, n, hnmem, hss, hnil, hcsn, rfl⟩

/-- **`G_g` preserves `𝔪₂`**: it preserves `𝔤_g` and `Φ(𝔤'_{h'})`
(`conj_mem_map_lieCentralizer_fixAmb`), and the trace form is `G`-invariant (`bilin_conj`). -/
theorem conj_mem_lieOrthFixAmb
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (h' : ↥(d').G)
    {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient))
    {g : d.ambientˣ} (hg : g ∈ grpCentralizer d.G
      ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
    {Z : d.ambient} (hZ : Z ∈ d.lieOrthFixAmb hx h' u) :
    (g : d.ambient) * Z * (↑g⁻¹ : d.ambient) ∈ d.lieOrthFixAmb hx h' u := by
  have hiff := fun W => d.mem_lieOrthFixAmb_iff hx h' hu hcent hss (Z := W)
  obtain ⟨hZh, hZo⟩ := (hiff Z).mp hZ
  refine (hiff _).mpr ⟨conj_mem_lieCentralizer (fun k hk Y hY => d.conj_mem_lie ⟨k, hk⟩ hY) hg hZh,
    fun m hm => ?_⟩
  have hgG : g ∈ d.G := (Subgroup.mem_inf.mp hg).1
  have hgi : g⁻¹ ∈ grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) :=
    Subgroup.inv_mem _ hg
  have hm' := d.conj_mem_lieMapFixAmb hx hxss h' hfu hcent hgi hm
  have e : m = (g : d.ambient) * (((g⁻¹ : d.ambientˣ) : d.ambient) * m *
      (((g⁻¹)⁻¹ : d.ambientˣ) : d.ambient)) * ((g⁻¹ : d.ambientˣ) : d.ambient) := by
    simp only [inv_inv, ← mul_assoc, Units.mul_inv, one_mul]
    rw [mul_assoc, Units.mul_inv, mul_one]
  change d.bilin m _ = 0
  rw [e]
  exact (d.bilin_conj ⟨g, hgG⟩ _ Z).trans (hZo _ hm')

/-- **`G_g` acts independently on `Φ(𝔤'_{h'})` and `𝔪₂`**: write `gᵢ = fixEmbed(a'ᵢ) · sᵢ` with `sᵢ`
commuting with the image of `Φ` (`exists_fixEmbed_mul_of_commute_fixEmbed_mul_of_isSS`); then
`fixEmbed(a'₁) · s₂ ∈ G_g` acts as `g₁` on `Φ(𝔤'_{h'})` (where `sᵢ` acts trivially) and as `g₂` on
`𝔪₂` (where `fixEmbed(a'ᵢ)` acts trivially). -/
theorem exists_conj_eq_conj_fixAmb
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (h' : ↥(d').G)
    {u : ↥(GSpin d.QW)} (hfu : fixedSub u = fixedSub x)
    (huss : IsSS F ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    {g₁ g₂ : d.ambientˣ}
    (hg₁ : g₁ ∈ grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
    (hg₂ : g₂ ∈ grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ)) :
    ∃ g ∈ grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ),
      (∀ Y ∈ d.lieMapFixAmb hx h',
        (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) = (g₁ : d.ambient) * Y * (↑g₁⁻¹ : d.ambient)) ∧
      (∀ Z ∈ d.lieOrthFixAmb hx h' u,
        (g : d.ambient) * Z * (↑g⁻¹ : d.ambient) = (g₂ : d.ambient) * Z * (↑g₂⁻¹ : d.ambient)) := by
  have hsplit : ∀ g ∈ grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ),
      ∃ a' : ↥(d').G, a' * h' = h' * a' ∧ ∃ s : ↥d.G,
        g = ((d.fixEmbed hx a' : ↥d.G) : d.ambientˣ) * ((s : ↥d.G) : d.ambientˣ) ∧
        (∀ b, Commute (((s : ↥d.G) : d.ambientˣ) : d.ambient) (Φ b)) ∧
          s * d.diag u = d.diag u * s := by
    intro g hg
    obtain ⟨hgG, hgc⟩ := Subgroup.mem_inf.mp hg
    have hg' : (⟨g, hgG⟩ : ↥d.G) * (d.fixEmbed hx h' * d.diag u) =
        (d.fixEmbed hx h' * d.diag u) * ⟨g, hgG⟩ :=
      Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp hgc).eq
    have L := d.exists_fixEmbed_mul_of_commute_fixEmbed_mul_of_isSS hx hxss h' (u := u) hfu huss
    obtain ⟨a', ha', s, e, hs, hsu⟩ := L hcent hg'
    exact ⟨a', ha', s, congrArg Subtype.val e, hs, hsu⟩
  obtain ⟨a₁, ha₁, s₁, e₁, hs₁, -⟩ := hsplit g₁ hg₁
  obtain ⟨a₂, -, s₂, e₂, hs₂, hs₂u⟩ := hsplit g₂ hg₂
  have hpΦ : ∀ (a : ↥(d').G), (((d.fixEmbed hx a : ↥d.G) : d.ambientˣ) : d.ambient) =
      Φ (((a : ↥(d').G) : (d').ambientˣ) : (d').ambient) := fun _ => rfl
  have hD : ∀ b, Commute (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) (Φ b) :=
    d.commute_fixAmb_of_fixedSub_le hx hfu.ge
  refine ⟨((d.fixEmbed hx a₁ : ↥d.G) : d.ambientˣ) * ((s₂ : ↥d.G) : d.ambientˣ), ?_,
    fun Y hY => ?_, fun Z hZ => ?_⟩
  · -- `fixEmbed(a'₁) · s₂ ∈ G_g`
    refine Subgroup.mem_inf.mpr ⟨(d.fixEmbed hx a₁ * s₂).property,
      Subgroup.mem_centralizer_singleton_iff.mpr (Units.ext ?_)⟩
    have hg0 : (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) =
        Φ (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient) *
          (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) := by
      rw [Subgroup.coe_mul, Units.val_mul]; rfl
    have hah : Commute (((a₁ : ↥(d').G) : (d').ambientˣ) : (d').ambient)
        (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient) :=
      congrArg (fun k : ↥(d').G => ((k : (d').ambientˣ) : (d').ambient)) ha₁
    have hsu : Commute (((s₂ : ↥d.G) : d.ambientˣ) : d.ambient)
        (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) :=
      congrArg (fun k : ↥d.G => ((k : d.ambientˣ) : d.ambient)) hs₂u
    have hc : Commute ((((d.fixEmbed hx a₁ : ↥d.G) : d.ambientˣ) *
        ((s₂ : ↥d.G) : d.ambientˣ) : d.ambientˣ) : d.ambient)
        (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) := by
      rw [Units.val_mul, hg0, hpΦ]
      exact Commute.mul_left ((hah.map Φ).mul_right (hD _).symm) ((hs₂ _).mul_right hsu)
    exact hc.eq
  · -- on `Φ(𝔤'_{h'})`
    obtain ⟨Y', -, rfl⟩ := (d.mem_lieMapFixAmb hx h').mp hY
    rw [e₁, units_conj_mul_eq_left _ _ (show Commute _ ((Φ).toLieHom Y') from hs₁ Y'),
      units_conj_mul_eq_left _ _ (show Commute _ ((Φ).toLieHom Y') from hs₂ Y')]
  · -- on `𝔪₂`
    have hZc := d.commute_fixAmb_of_mem_lieOrthFixAmb hx hZ
    have hc : ∀ (a : ↥(d').G) (q : d.ambientˣ), (∀ b, Commute (q : d.ambient) (Φ b)) →
        Commute (((d.fixEmbed hx a : ↥d.G) : d.ambientˣ) : d.ambient)
          ((q : d.ambient) * Z * ((q⁻¹ : d.ambientˣ) : d.ambient)) := fun a q hq => by
      rw [hpΦ]
      exact (((hq _).mul_left (hZc _)).mul_left (hq _).units_inv_left).symm
    rw [e₂, units_conj_mul_eq_right _ _ (hc a₁ _ hs₂), units_conj_mul_eq_right _ _
      (hc a₂ _ hs₂)]

/-- `Φ(𝔤'_{h'})` and `lieOrthFixAmb` commute. -/
theorem commute_map_lieOrthFixAmb (h' : ↥(d').G) (u : ↥(GSpin d.QW)) {a c : d.ambient}
    (ha : a ∈ d.lieMapFixAmb hx h')
    (hc : c ∈ d.lieOrthFixAmb hx h' u) : Commute a c := by
  obtain ⟨Y, -, rfl⟩ := (d.mem_lieMapFixAmb hx h').mp ha
  exact (d.commute_fixAmb_of_mem_lieOrthFixAmb hx hc Y).symm

/-- **Nilpotency splits along `Φ(𝔤'_{h'}) ⊕ 𝔪₂`**: both summands are closed under Jordan parts
(`exists_jordan_map_fixAmb`, `exists_jordan_lieOrthFixAmb`), so
`isNilpotent_of_isNilpotent_add_of_jordan` applies. -/
theorem nil_comp_fixAmb (h' : ↥(d').G) {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    (hfu : fixedSub u = fixedSub x)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) {a c : d.ambient}
    (ha : a ∈ d.lieMapFixAmb hx h')
    (hc : c ∈ d.lieOrthFixAmb hx h' u) (hac : IsNilpotent (a + c)) :
    IsNilpotent a ∧ IsNilpotent c := by
  obtain ⟨-, hdisj⟩ := d.toSubmodule_lieCentralizer_eq_sup_fixAmb hx h' hu hfu hcent hss
  exact isNilpotent_of_isNilpotent_add_of_jordan hdisj
    (fun _ ha _ hc => d.commute_map_lieOrthFixAmb hx h' u ha hc)
    (fun _ ha => d.exists_jordan_map_fixAmb hx h' ha)
    (fun _ hc => d.exists_jordan_lieOrthFixAmb hx h' u hc) ha hc hac

/-- **Semisimplicity splits along `Φ(𝔤'_{h'}) ⊕ 𝔪₂`**: both summands are closed under Jordan parts
(`exists_jordan_map_fixAmb`, `exists_jordan_lieOrthFixAmb`), so `isSS_of_isSS_add_of_jordan`
applies. -/
theorem isSS_comp_fixAmb (h' : ↥(d').G) {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    (hfu : fixedSub u = fixedSub x)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) {a c : d.ambient}
    (ha : a ∈ d.lieMapFixAmb hx h')
    (hc : c ∈ d.lieOrthFixAmb hx h' u) (hac : IsSS F (a + c)) : IsSS F a ∧ IsSS F c := by
  obtain ⟨-, hdisj⟩ := d.toSubmodule_lieCentralizer_eq_sup_fixAmb hx h' hu hfu hcent hss
  exact isSS_of_isSS_add_of_jordan hdisj
    (fun _ ha _ hc => d.commute_map_lieOrthFixAmb hx h' u ha hc)
    (fun _ ha => d.exists_jordan_map_fixAmb hx h' ha)
    (fun _ hc => d.exists_jordan_lieOrthFixAmb hx h' u hc) ha hc hac

/-- `conj_mem_lieMapFixAmb` in the form of `IsIdealSum.conj₁`. -/
private theorem forall_conj_mem_lieMapFixAmb
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (h' : ↥(d').G)
    {u : ↥(GSpin d.QW)} (hfu : fixedSub u = fixedSub x)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g) :
    ∀ g ∈ grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ),
      ∀ Y ∈ d.lieMapFixAmb hx h', (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈
        d.lieMapFixAmb hx h' :=
  fun _ hg _ hY => d.conj_mem_lieMapFixAmb hx hxss h' hfu hcent hg hY

/-- `conj_mem_lieOrthFixAmb` in the form of `IsIdealSum.conj₂`. -/
private theorem forall_conj_mem_lieOrthFixAmb
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (h' : ↥(d').G)
    {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) :
    ∀ g ∈ grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ),
      ∀ Z ∈ d.lieOrthFixAmb hx h' u, (g : d.ambient) * Z * (↑g⁻¹ : d.ambient) ∈
        d.lieOrthFixAmb hx h' u :=
  fun _ hg _ hZ => d.conj_mem_lieOrthFixAmb hx hxss h' hu hfu hcent hss hg hZ

/-- `exists_conj_eq_conj_fixAmb` in the form of `IsIdealSum.indep`. -/
private theorem forall_exists_conj_eq_conj_fixAmb
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (h' : ↥(d').G)
    {u : ↥(GSpin d.QW)} (hfu : fixedSub u = fixedSub x)
    (huss : IsSS F ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g) :
    ∀ g₁ ∈ grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ),
      ∀ g₂ ∈ grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ),
      ∃ g ∈ grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ),
        (∀ Y ∈ d.lieMapFixAmb hx h',
          (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) = (g₁ : d.ambient) * Y * (↑g₁⁻¹ : d.ambient)) ∧
        (∀ Z ∈ d.lieOrthFixAmb hx h' u,
          (g : d.ambient) * Z * (↑g⁻¹ : d.ambient) = (g₂ : d.ambient) * Z * (↑g₂⁻¹ : d.ambient)) :=
  fun _ hg₁ _ hg₂ => d.exists_conj_eq_conj_fixAmb hx hxss h' hfu huss hcent hg₁ hg₂

/-- **The centralizer at `g = fixEmbed(h') · diag u` is a sum of two commuting ideals**, for `x`
semisimple, `u ∈ T_x` semisimple with `W'_u = W'_x`, `G_g ⊆ G_x` and `h'` semisimple:
`(G_g, 𝔤_g, Φ(𝔤'_{h'}), 𝔪₂)` is an `IsIdealSum` (`toSubmodule_lieCentralizer_eq_sup_fixAmb`;
`𝔪₂` commutes with the image of `Φ`; nilpotency splits since both summands are closed under Jordan
parts, `nil_comp_fixAmb`; `conj_mem_lieMapFixAmb`, `conj_mem_lieOrthFixAmb`,
`exists_conj_eq_conj_fixAmb`). -/
theorem isIdealSum_fixAmb
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (h' : ↥(d').G)
    {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x)
    (huss : IsSS F ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) :
    IsIdealSum (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
      (lieCentralizer d.lie (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient))
      (d.lieMapFixAmb hx h') (d.lieOrthFixAmb hx h' u) :=
  have hsd := d.toSubmodule_lieCentralizer_eq_sup_fixAmb hx h' hu hfu hcent hss
  ⟨hsd.1, hsd.2, fun _ ha _ hc => d.commute_map_lieOrthFixAmb hx h' u ha hc,
    fun _ ha _ hc => d.nil_comp_fixAmb hx h' hu hfu hcent hss ha hc,
    d.forall_conj_mem_lieMapFixAmb hx hxss h' hfu hcent,
    d.forall_conj_mem_lieOrthFixAmb hx hxss h' hu hfu hcent hss,
    d.forall_exists_conj_eq_conj_fixAmb hx hxss h' hfu huss hcent⟩

/-- **The trace form is nondegenerate on `𝔪₂`** (it is nondegenerate on `𝔤_g` for semisimple `g`,
and `Φ(𝔤'_{h'}) ⊥ 𝔪₂`). -/
theorem restrictForm_lieOrthFixAmb_nondegenerate
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (h' : ↥(d').G)
    {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x)
    (huss : IsSS F ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) :
    (restrictForm (d.lieOrthFixAmb hx h' u) d.bilin).Nondegenerate :=
  (d.isIdealSum_fixAmb hx hxss h' hu hfu huss hcent hss).restrictForm_nondegenerate_right
    (fun _ ha _ hc => d.bilin_orth_fixAmb hx h' u ha hc)
    (restrictForm_lieCentralizer_nondegenerate d _ (d.isSS_fixEmbed_mul_of_isSS hx h' hfu huss hss))

/-- `𝔪₁ ⊥ 𝔪₂` (`bilin_orth_fixAmb`) in the form of the hypothesis `horth` of the product
formulas. -/
theorem forall_bilin_orth_fixAmb (h' : ↥(d').G) (u : ↥(GSpin d.QW)) :
    ∀ a ∈ d.lieMapFixAmb hx h', ∀ c ∈ d.lieOrthFixAmb hx h' u,
      d.bilin a c = 0 ∧ d.bilin c a = 0 :=
  fun _ ha _ hc => d.bilin_orth_fixAmb hx h' u ha hc

/-- `isSS_comp_fixAmb` in the form of the hypothesis `hss` of the product formulas. -/
theorem forall_isSS_comp_fixAmb (h' : ↥(d').G) {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    (hfu : fixedSub u = fixedSub x)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) :
    ∀ a ∈ d.lieMapFixAmb hx h', ∀ c ∈ d.lieOrthFixAmb hx h' u, IsSS F (a + c) →
      IsSS F a ∧ IsSS F c :=
  fun _ ha _ hc hac => d.isSS_comp_fixAmb hx h' hu hfu hcent hss ha hc hac

/-- **Orbit measures and `ĵ` on `𝔪₁`** (`exists_isOrbitMeasure_isJHat_map_fixAmb_of_isSS`, for
`lieMapFixAmb`). -/
theorem exists_isOrbitMeasure_isJHat_lieMapFixAmb (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (h' : ↥(d').G)
    {u : ↥(GSpin d.QW)} (hfu : fixedSub u = fixedSub x)
    (huss : IsSS F ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient))
    (O : NilOrbit (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
      (d.lieMapFixAmb hx h')) :
    (∃ μ, IsOrbitMeasure (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
        (d.lieMapFixAmb hx h') d.bilin ψ O μ) ∧
      ∃ j, IsJHat (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
        (d.lieMapFixAmb hx h') d.bilin ψ O j :=
  d.exists_isOrbitMeasure_isJHat_map_fixAmb_of_isSS hx ψ hxss h' hfu huss hcent hss O

end GGPData

end GSpinGGP
