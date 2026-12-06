/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.FixLieCentralizer
import GSpinGGP.TraceFormula.GermExp
import GSpinGGP.TraceFormula.SelfDual
import GSpinGGP.TraceFormula.LuoTransfer
import GSpinGGP.TraceFormula.GermTranslate

/-!
# The central summand of `𝔤_g` at `g = fixEmbed(h') · diag u`

Let `x ∈ GSpin(W)(F)` be semisimple with `W'_x` nondegenerate, `d' = d.restrictFix x hx`,
`Φ : C(W'_x) × C(V'_x) → C(W) × C(V)` the algebra map induced by the inclusions, and
`g = fixEmbed(h') · diag u` with `h' ∈ G'(F)` semisimple and `u ∈ T_x ∩ Γ(G,H)`, `W'_u = W'_x`,
`G_g ⊆ G_x`. Put `𝔥 = 𝔤_g` and `𝔪 = Φ(𝔤'_{h'})`.

* `restrictForm_map_fixAmb_nondegenerate`: the trace form is nondegenerate on `𝔪` (it is `2^k`
  times the trace form of `d'` there, `bilin_fixAmb`, nondegenerate on `𝔤'_{h'}`).
* `isSS_of_commute_fixAmb`: an element of `𝔤` commuting with the image of `Φ` and with `diag u` is
  semisimple.
* `commute_of_mem_inf_orthogonal_fixAmb`: every element of `𝔥 ∩ 𝔪^⊥` commutes with `𝔥`
  (`commute_of_mem_inf_orthogonal`, with `[𝔥, 𝔥] ⊆ 𝔪` from `exists_commutator_eq_fixAmb`).
* `isSS_of_mem_inf_orthogonal_fixAmb`: every element of `𝔥 ∩ 𝔪^⊥` is semisimple.
* `centralSummand_fixAmb`: these hypotheses packaged together.
* `exists_fixEmbed_mul_of_commute_diag`: for semisimple `x`, an element of `Z_G(x)` is
  `fixEmbed(a') · s` with `s` commuting with the image of `Φ`.
* `conj_mem_map_lieCentralizer_fixAmb`: `G_g` preserves `𝔪` (the hypothesis `hG𝔪`).
* `jHat_eq_of_central_fixAmb`: `jHat_eq_of_central_in` at `g`, all hypotheses discharged.
* `exists_fixEmbed_mul_of_commute_fixEmbed_mul`: every element of `G_g` is `fixEmbed(a') · s` with
  `a' ∈ G'_{h'}` and `s` commuting with the image of `Φ` and with `diag u`.
* `commute_specP_of_mul_eq_algebraMap_mul`, `specP_apply_eq_of_commute_ι`: two facts on `P`.

With `toSubmodule_eq_inf_orthogonal_sup`, these are the hypotheses `hsum`, `hdisj`, `horth`, `hcen`,
`hss` and `hnd𝔪` of `jHat_eq_of_central_in` for `𝔷 = 𝔥 ∩ 𝔪^⊥` (Thesis §6.5 and Prop 12.1.1(i);
Beuzart-Plessis, Astérisque 418, §11.2).
-/

open CliffordAlgebra

namespace GSpinGGP

section Generic

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- If `y t = r · t y` in `C(V)` for a scalar `r`, then `P(y)` and `P(t)` commute. -/
theorem commute_specP_of_mul_eq_algebraMap_mul [Invertible (2 : K)] {Q : QuadraticForm K V}
    {t y : ↥(GSpin Q)} {r : K}
    (h : ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ((t : (CliffordAlgebra Q)ˣ) :
      CliffordAlgebra Q) = algebraMap K _ r * (((t : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
        ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))) :
    Commute (specP Q y) (specP Q t) := by
  refine LinearEquiv.ext fun v => ?_
  change specP Q y (specP Q t v) = specP Q t (specP Q y v)
  apply ι_injective Q
  have hy := fun w => (mul_ι_eq_ι_specP_mul y w).trans (by rw [LinearEquiv.coe_coe])
  have ht := fun w => (mul_ι_eq_ι_specP_mul t w).trans (by rw [LinearEquiv.coe_coe])
  generalize hY : ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = Y at h hy
  generalize hT : ((t : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = T at h ht
  have e1 : ι Q (specP Q y (specP Q t v)) * (Y * T) = (Y * T) * ι Q v := by
    symm; rw [mul_assoc, ht, ← mul_assoc, hy, mul_assoc]
  have e2 : ι Q (specP Q t (specP Q y v)) * (T * Y) = (T * Y) * ι Q v := by
    symm; rw [mul_assoc, hy, ← mul_assoc, ht, mul_assoc]
  have e3 : ι Q (specP Q t (specP Q y v)) * (Y * T) = (Y * T) * ι Q v := by
    rw [h, ← mul_assoc, ← Algebra.commutes, mul_assoc, e2, ← mul_assoc]
  subst hY hT
  exact (Units.mul_left_inj ((y : (CliffordAlgebra Q)ˣ) * (t : (CliffordAlgebra Q)ˣ))).mp
    (by rw [Units.val_mul]; exact e1.trans e3.symm)

/-- If `g ∈ GSpin(V)` commutes with `ι(v)`, then `P(g)` fixes `v`. -/
theorem specP_apply_eq_of_commute_ι [Invertible (2 : K)] {Q : QuadraticForm K V}
    {g : ↥(GSpin Q)} {v : V}
    (h : ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q v =
      ι Q v * ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) :
    specP Q g v = v := by
  apply ι_injective Q
  have := mul_ι_eq_ι_specP_mul g v
  rw [h, LinearEquiv.coe_coe] at this
  exact ((Units.mul_left_inj (g : (CliffordAlgebra Q)ˣ)).mp this).symm

end Generic

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

local notation "d'" => d.restrictFix x hx

set_option quotPrecheck false in
local notation "Φ" =>
  (CliffordAlgebra.map (GGPData.fixIsoW _ x)).prodMap (CliffordAlgebra.map (GGPData.fixIsoV _ hx))

/-- The trace form is reflexive (it is symmetric, `ggp_bilin_symm`). -/
theorem bilin_isRefl : d.bilin.IsRefl := fun X Y h => by rw [ggp_bilin_symm]; exact h

/-- **The trace form is nondegenerate on `Φ(𝔤'_{h'})`** for semisimple `h'`: on the image it is
`2^k` times the trace form of `d'` (`bilin_fixAmb`), which is nondegenerate on `𝔤'_{h'}`
(`restrictForm_lieCentralizer_nondegenerate`), and `Φ` is injective. -/
theorem restrictForm_map_fixAmb_nondegenerate (h' : ↥(d').G)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) :
    (restrictForm ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
      (d').ambient)).map (Φ).toLieHom) d.bilin).Nondegenerate := by
  have hrefl : (restrictForm ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
      (d').ambient)).map (Φ).toLieHom) d.bilin).IsRefl := fun X Y h => by
    change d.bilin _ _ = 0
    rw [ggp_bilin_symm]; exact h
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hrefl).mpr ?_
  rintro ⟨m, hm⟩ hzero
  obtain ⟨Y, hY, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hm
  have hnd' := restrictForm_lieCentralizer_nondegenerate (d') h' hss
  have h2 : (2 : F) ^ (d.m - d.fixDim x) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hY0 : (⟨Y, hY⟩ : ↥(lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
      (d').ambient))) = 0 := hnd'.1 _ fun Y' => by
    have := hzero ⟨(Φ).toLieHom Y', (LieSubalgebra.mem_map _ _ _).mpr ⟨Y', Y'.property, rfl⟩⟩
    change d.bilin (Φ Y) (Φ (Y' : (d').ambient)) = 0 at this
    rw [d.bilin_fixAmb hx] at this
    exact (mul_eq_zero.mp this).resolve_left h2
  have hY0' : Y = 0 := congrArg Subtype.val hY0
  subst hY0'
  exact Subtype.ext (map_zero (Φ).toLieHom)

/-- **`hcen` at `g = fixEmbed(h') · diag u`**: every element of `𝔤_g ∩ Φ(𝔤'_{h'})^⊥` commutes with
`𝔤_g`. `commute_of_mem_inf_orthogonal` applies: the trace form is reflexive (`bilin_isRefl`) and
invariant (`bilin_lie_invariant`), nondegenerate on `Φ(𝔤'_{h'})`
(`restrictForm_map_fixAmb_nondegenerate`), `Φ(𝔤'_{h'}) ⊆ 𝔤_g`
(`map_mem_lieCentralizer_fixEmbed_mul`) and `[𝔤_g, 𝔤_g] ⊆ Φ(𝔤'_{h'})`
(`exists_commutator_eq_fixAmb`). -/
theorem commute_of_mem_inf_orthogonal_fixAmb (h' : ↥(d').G) {u : ↥(GSpin d.QW)}
    (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x) (huΓ : d.IsGammaElt u)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) {Z a : d.ambient}
    (hZ : Z ∈ (lieCentralizer d.lie
        (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)).toSubmodule ⊓
      d.bilin.orthogonal ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom).toSubmodule)
    (ha : a ∈ lieCentralizer d.lie
      (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)) :
    Commute Z a := by
  refine commute_of_mem_inf_orthogonal d.bilin_isRefl d.bilin_lie_invariant ?_
    (d.restrictForm_map_fixAmb_nondegenerate hx h' hss) ?_ hZ ha
  · intro m hm
    obtain ⟨Y, hY, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hm
    exact d.map_mem_lieCentralizer_fixEmbed_mul hx h' hfu hY
  · intro b hb b' hb'
    obtain ⟨Y, hY, e⟩ := d.exists_commutator_eq_fixAmb hx h' hu hfu huΓ hcent hb hb'
    rw [e]
    exact (LieSubalgebra.mem_map _ _ _).mpr ⟨Y, hY, rfl⟩

/-- **The commuting part is semisimple**: at a `Γ`-element `u ∈ T_x` with `W'_u = W'_x`, an
element `C ∈ 𝔤` commuting with the image of `Φ` and with `diag u` is semisimple. On `W`, `C` lies
in the centralizer of `u` and kills `W'_u` (`isSS_of_commute_of_isGammaElt`); on `V` it is
`C(W ↪ V)(Y) + r` with `Y` of the same kind (`exists_snd_eq_map_inl_add`). -/
theorem isSS_of_commute_fixAmb {u : ↥(GSpin d.QW)} (hfu : fixedSub u = fixedSub x)
    (huΓ : d.IsGammaElt u) {C : d.ambient} (hC : C ∈ d.lie) (hCb : ∀ b, Commute C (Φ b))
    (hCu : Commute C (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)) : IsSS F C := by
  have hkill : ∀ {X : CliffordAlgebra d.QW}, X ∈ gspin d.QW →
      (∀ v ∈ fixedSub u, ⁅X, ι d.QW v⁆ = 0) → ∀ v ∈ fixedSub u, adV d.QW X v = 0 :=
    fun hX hXv v hv => by
      apply ι_injective d.QW
      rw [ι_adV hX, map_zero, ← Ring.lie_def]
      exact hXv v hv
  refine isSS_prod ?_ ?_
  · refine d.isSS_of_commute_of_isGammaElt huΓ hC.1
      (congr($(hCu.eq).1) : C.1 * ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * C.1).symm (hkill hC.1 ?_)
    intro v hv
    obtain ⟨w, rfl⟩ := d.fixIsoW_surj x (hfu ▸ hv)
    have h := congrArg Prod.fst (hCb (ι _ w, 0)).eq
    simp only [Prod.fst_mul] at h
    change C.1 * CliffordAlgebra.map (d.fixIsoW x) (ι _ w) =
      CliffordAlgebra.map (d.fixIsoW x) (ι _ w) * C.1 at h
    rw [CliffordAlgebra.map_apply_ι] at h
    rw [Ring.lie_def, h, sub_self]
  · obtain ⟨Y, hY, hYf, r, hr⟩ := d.exists_snd_eq_map_inl_add hx hfu hC hCb hCu
    obtain ⟨hYg, hYu⟩ := mem_lieCentralizer.mp hY
    have hYss : IsSS F Y := d.isSS_of_commute_of_isGammaElt huΓ hYg hYu (hkill hYg hYf)
    rw [hr]
    exact isSS_add_of_commute (Algebra.commute_algebraMap_right r _)
      (isSS_algHom _ hYss) (isSS_algebraMap r)

/-- **`hss` at `g = fixEmbed(h') · diag u`**: every element `Z` of `𝔤_g ∩ Φ(𝔤'_{h'})^⊥` is
semisimple. Write `Z = Φ Y + C` with `Y ∈ 𝔤'_{h'}` and `C ∈ 𝔤` commuting with the image of `Φ` and
with `diag u` (`exists_mem_lieCentralizer_fixAmb_sub`). The scalar pair `c` of `C` lies in
`𝔤'_{h'}`, and `b(Z, Φ Y') = 2^k b'(Y + c, Y')` for all `Y'` (`bilin_fixAmb`,
`bilin_fixAmb_of_commute`), so `Y = -c` by nondegeneracy on `𝔤'_{h'}`
(`restrictForm_lieCentralizer_nondegenerate`). Hence `Z = C - Φ c` is a sum of commuting
semisimple elements (`isSS_of_commute_fixAmb`). -/
theorem isSS_of_mem_inf_orthogonal_fixAmb (h' : ↥(d').G) {u : ↥(GSpin d.QW)}
    (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x) (huΓ : d.IsGammaElt u)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) {Z : d.ambient}
    (hZ : Z ∈ (lieCentralizer d.lie
        (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)).toSubmodule ⊓
      d.bilin.orthogonal ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom).toSubmodule) :
    IsSS F Z := by
  obtain ⟨Y, hY, hC, hCb, hCu⟩ := d.exists_mem_lieCentralizer_fixAmb_sub hx h' hu hcent hZ.1
  set C := Z - Φ Y with hCdef
  set c : (d').ambient :=
    (algebraMap F _ (scalarTrace d.QW C.1), algebraMap F _ (scalarTrace d.QV C.2)) with hcdef
  have hc : c ∈ lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient) := by
    refine mem_lieCentralizer.mpr ⟨⟨?_, ?_⟩, ?_⟩
    · change algebraMap F _ _ ∈ _
      rw [Algebra.algebraMap_eq_smul_one]; exact (gspin _).smul_mem _ (one_mem_gspin _)
    · change algebraMap F _ _ ∈ _
      rw [Algebra.algebraMap_eq_smul_one]; exact (gspin _).smul_mem _ (one_mem_gspin _)
    · ext
      · exact (Algebra.commute_algebraMap_right _ _).eq
      · exact (Algebra.commute_algebraMap_right _ _).eq
  have hYc := add_mem hY hc
  have h2 : (2 : F) ^ (d.m - d.fixDim x) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hzero : (⟨Y + c, hYc⟩ : ↥(lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
      (d').ambient))) = 0 :=
    (restrictForm_lieCentralizer_nondegenerate (d') h' hss).1 _ fun Y' => by
      have h0 := hZ.2 _ ((LieSubalgebra.mem_map _ _ _).mpr ⟨Y', Y'.property, rfl⟩)
      change d.bilin (Φ (Y' : (d').ambient)) Z = 0 at h0
      rw [ggp_bilin_symm, show Z = Φ Y + C by rw [hCdef, add_sub_cancel], map_add,
        LinearMap.add_apply, d.bilin_fixAmb hx, d.bilin_fixAmb_of_commute hx hC hCb, ← mul_add,
        ← LinearMap.add_apply, ← map_add] at h0
      exact (mul_eq_zero.mp h0).resolve_left h2
  have hYeq : Y = -c := eq_neg_of_add_eq_zero_left (congrArg Subtype.val hzero)
  have hZeq : Z = Φ Y + C := by rw [hCdef, add_sub_cancel]
  have hcss : IsSS F c := isSS_prod (isSS_algebraMap _) (isSS_algebraMap _)
  have hYss : IsSS F Y := by
    rw [hYeq, ← neg_one_smul F c]; exact isSS_smul _ hcss
  rw [hZeq]
  exact isSS_add_of_commute (hCb Y).symm (isSS_algHom _ hYss)
    (d.isSS_of_commute_fixAmb hx hfu huΓ hC hCb hCu)

/-- **The central summand at `g = fixEmbed(h') · diag u`**, packaged: for `𝔥 = 𝔤_g`,
`𝔪 = Φ(𝔤'_{h'})` and `𝔷 = 𝔥 ∩ 𝔪^⊥`, the hypotheses `hsum`, `hdisj`, `hcen`, `hss`, `horth` and
`hnd𝔪` of `jHat_eq_of_central_in` hold (`toSubmodule_eq_inf_orthogonal_sup`,
`commute_of_mem_inf_orthogonal_fixAmb`, `isSS_of_mem_inf_orthogonal_fixAmb`,
`restrictForm_map_fixAmb_nondegenerate`). -/
theorem centralSummand_fixAmb (h' : ↥(d').G) {u : ↥(GSpin d.QW)}
    (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x) (huΓ : d.IsGammaElt u)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) :
    let 𝔥 := lieCentralizer d.lie (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)
    let 𝔪 := (lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
      (d').ambient)).map (Φ).toLieHom
    let 𝔷 := 𝔥.toSubmodule ⊓ d.bilin.orthogonal 𝔪.toSubmodule
    𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule ∧ Disjoint 𝔷 𝔪.toSubmodule ∧
      (∀ Z ∈ 𝔷, ∀ a ∈ 𝔥, Commute Z a) ∧ (∀ Z ∈ 𝔷, IsSS F Z) ∧
      (∀ Z ∈ 𝔷, ∀ Y ∈ 𝔪, d.bilin Z Y = 0) ∧ (restrictForm 𝔪 d.bilin).Nondegenerate := by
  intro 𝔥 𝔪 𝔷
  have hnd := d.restrictForm_map_fixAmb_nondegenerate hx h' hss
  have hle : 𝔪 ≤ 𝔥 := fun m hm => by
    obtain ⟨Y, hY, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hm
    exact d.map_mem_lieCentralizer_fixEmbed_mul hx h' hfu hY
  obtain ⟨hsum, hdisj, horth⟩ := toSubmodule_eq_inf_orthogonal_sup d.bilin_isRefl hle hnd
  exact ⟨hsum, hdisj,
    fun Z hZ a ha => d.commute_of_mem_inf_orthogonal_fixAmb hx h' hu hfu huΓ hcent hss hZ ha,
    fun Z hZ => d.isSS_of_mem_inf_orthogonal_fixAmb hx h' hu hfu huΓ hcent hss hZ, horth, hnd⟩

/-- `pair (g₁, g₂)` commutes with the image of `Φ` when `g₁` fixes `W'_x` and `g₂` fixes `V'_x`
pointwise. -/
theorem commute_fixAmb_pair {g₁ : ↥(GSpin d.QW)} {g₂ : ↥(GSpin d.QV)}
    (h₁ : ∀ w, specP d.QW g₁ (d.fixIsoW x w) = d.fixIsoW x w)
    (h₂ : ∀ v, specP d.QV g₂ (d.fixIsoV hx v) = d.fixIsoV hx v) (b : (d').ambient) :
    Commute (((d.pair (g₁, g₂) : ↥d.G) : d.ambientˣ) : d.ambient) (Φ b) :=
  Prod.ext (commute_cliffordMap_of_specP_eq (d.fixIsoW x) h₁ b.1).eq
    (commute_cliffordMap_of_specP_eq (d.fixIsoV hx) h₂ b.2).eq

/-- **`Z_G(x) = Φ(G'_x) · (commutant of the image of `Φ`)`**: for semisimple `x`, every `g ∈ G(F)`
commuting with `diag x` is `fixEmbed(a') · s` with `a' ∈ G'_x(F)` and `s ∈ G(F)` commuting with the
image of `Φ`. From `Z_G(x) = G'_x · (T_x × T_x)` (`centralizer_diag_eq_of_isSS`): the elements of
the torus parts fix `W'_x`, `V'_x` pointwise, and such products form a subgroup. -/
theorem exists_fixEmbed_mul_of_commute_diag
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) {g : ↥d.G}
    (hg : g * d.diag x = d.diag x * g) :
    ∃ a' : ↥(d').G, ∃ s : ↥d.G, g = d.fixEmbed hx a' * s ∧
      ∀ b, Commute (((s : ↥d.G) : d.ambientˣ) : d.ambient) (Φ b) := by
  have hc : ∀ s : ↥d.G, (∀ b, Commute (((s : ↥d.G) : d.ambientˣ) : d.ambient) (Φ b)) →
      ∀ a' : ↥(d').G, s * d.fixEmbed hx a' = d.fixEmbed hx a' * s := fun s hs a' =>
    Subtype.ext (Units.ext (hs (((a' : ↥(d').G) : (d').ambientˣ) : (d').ambient)).eq)
  let S : Subgroup ↥d.G :=
    { carrier := {g | ∃ a' : ↥(d').G, ∃ s : ↥d.G, g = d.fixEmbed hx a' * s ∧
        ∀ b, Commute (((s : ↥d.G) : d.ambientˣ) : d.ambient) (Φ b)}
      mul_mem' := by
        rintro _ _ ⟨a₁, s₁, rfl, h₁⟩ ⟨a₂, s₂, rfl, h₂⟩
        refine ⟨a₁ * a₂, s₁ * s₂, ?_, fun b => ?_⟩
        · rw [map_mul, mul_assoc, ← mul_assoc s₁, hc s₁ h₁ a₂, mul_assoc, mul_assoc]
        · rw [Subgroup.coe_mul, Units.val_mul]
          exact (h₁ b).mul_left (h₂ b)
      one_mem' := ⟨1, 1, by rw [map_one, one_mul], fun b => by
        rw [OneMemClass.coe_one, Units.val_one]; exact Commute.one_left _⟩
      inv_mem' := by
        rintro _ ⟨a, s, rfl, h⟩
        refine ⟨a⁻¹, s⁻¹, ?_, fun b => ?_⟩
        · rw [mul_inv_rev, map_inv]
          exact (Commute.inv_inv (hc s h a)).eq
        · rw [InvMemClass.coe_inv]
          exact (h b).units_inv_left }
  have hmem : g ∈ Subgroup.centralizer {d.diag x} := Subgroup.mem_centralizer_singleton_iff.mpr hg
  rw [d.centralizer_diag_eq_of_isSS hx hxss] at hmem
  have hle : (d.fixEmbed hx).range ⊔ (d.torusOf x).map (d.pair.comp (MonoidHom.inl _ _)) ⊔
      ((d.torusOf x).map d.incl).map d.inr ≤ S := by
    refine sup_le (sup_le ?_ ?_) ?_
    · rintro _ ⟨a, rfl⟩
      exact ⟨a, 1, (mul_one _).symm, fun b => by
        rw [OneMemClass.coe_one, Units.val_one]; exact Commute.one_left _⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨1, d.pair (t, 1), by rw [map_one, one_mul]; rfl,
        d.commute_fixAmb_pair hx (fun w => ?_) (fun v => ?_)⟩
      · exact ht.2 _ (d.fixIsoW_mem x w)
      · rw [map_one]; rfl
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨1, d.pair (1, d.incl t), by rw [map_one, one_mul]; rfl,
        d.commute_fixAmb_pair hx (fun w => by rw [map_one]; rfl) (fun v => ?_)⟩
      have hmem : ((d.fixIsoW x v.1, v.2) : d.V) ∈ fixedSub (d.incl t) :=
        (d.mem_fixedSub_incl_iff t _ _).mpr (by
          have := ht.2 _ (d.fixIsoW_mem x v.1)
          simpa [fixedSub, sub_eq_zero] using this)
      simpa [fixedSub, sub_eq_zero] using hmem
  exact hle hmem

/-- **`hG𝔪` at `g = fixEmbed(h') · diag u`**: `G_g` preserves `Φ(𝔤'_{h'})`. An element of `G_g`
lies in `G_x` (`hcent`), so it is `fixEmbed(a') · s` with `s` commuting with the image of `Φ`
(`exists_fixEmbed_mul_of_commute_diag`); conjugation by it sends `Φ(Y)` to `Φ(a' Y a'⁻¹)`, and
`a' Y a'⁻¹` commutes with `h'` because `Φ(a' Y a'⁻¹)` commutes with `g = Φ(h') · diag u` and
`diag u` commutes with the image of `Φ`. -/
theorem conj_mem_map_lieCentralizer_fixAmb
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (h' : ↥(d').G)
    {u : ↥(GSpin d.QW)} (hfu : fixedSub u = fixedSub x)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    {g : d.ambientˣ} (hg : g ∈ grpCentralizer d.G
      ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
    {Y : d.ambient} (hY : Y ∈ (lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
      (d').ambient)).map (Φ).toLieHom) :
    (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈ (lieCentralizer (d').lie
      (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)).map (Φ).toLieHom := by
  obtain ⟨hgG, hgc⟩ := Subgroup.mem_inf.mp hg
  have hgc' := Subgroup.mem_centralizer_singleton_iff.mp hgc
  have hg' : (⟨g, hgG⟩ : ↥d.G) * (d.fixEmbed hx h' * d.diag u) =
      (d.fixEmbed hx h' * d.diag u) * ⟨g, hgG⟩ := Subtype.ext hgc'.eq
  obtain ⟨a', s, e, hs⟩ := d.exists_fixEmbed_mul_of_commute_diag hx hxss (hcent _ hg')
  obtain ⟨Y₀, hY₀, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hY
  set A : (d').ambientˣ := ((a' : ↥(d').G) : (d').ambientˣ) with hA
  set Y₁ : (d').ambient := (A : (d').ambient) * Y₀ * ((A⁻¹ : (d').ambientˣ) : (d').ambient)
    with hY₁
  set D : d.ambient := (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) with hD
  set H : (d').ambient := (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient) with hH
  have hgcoe : (g : d.ambient) = Φ (A : (d').ambient) * (((s : ↥d.G) : d.ambientˣ) : d.ambient) :=
    congrArg (fun k : ↥d.G => ((k : d.ambientˣ) : d.ambient)) e
  have hyc : (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) = Φ H * D := by
    rw [Subgroup.coe_mul, Units.val_mul]; rfl
  have hkey : (g : d.ambient) * Φ Y₀ = Φ Y₁ * g := by
    rw [hgcoe, mul_assoc, (hs Y₀).eq, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hY₁,
      mul_assoc _ _ (A : (d').ambient), Units.inv_mul, mul_one]
  have hconj : (g : d.ambient) * (Φ).toLieHom Y₀ * (↑g⁻¹ : d.ambient) = Φ Y₁ := by
    change (g : d.ambient) * Φ Y₀ * _ = _
    rw [hkey, mul_assoc, Units.mul_inv, mul_one]
  rw [hconj]
  refine (LieSubalgebra.mem_map _ _ _).mpr ⟨Y₁, mem_lieCentralizer.mpr ⟨?_, ?_⟩, rfl⟩
  · exact (d').conj_mem_lie_of_mem A a'.property Y₀ (mem_lieCentralizer.mp hY₀).1
  · have hΦY₀ := (mem_lieCentralizer.mp (d.map_mem_lieCentralizer_fixEmbed_mul hx h' hfu hY₀)).2
    rw [hyc] at hΦY₀
    have hgc'' : (g : d.ambient) * (Φ H * D) = Φ H * D * g := by
      rw [← hyc]; exact congrArg Units.val hgc'.eq
    -- `Φ Y₁ = g Φ(Y₀) g⁻¹` commutes with `Φ H * D`
    have h1 : Φ H * D * Φ Y₁ = Φ Y₁ * (Φ H * D) := by
      have hY₁' : Φ Y₁ = (g : d.ambient) * Φ Y₀ * (↑g⁻¹ : d.ambient) := hconj.symm
      have hgi : (↑g⁻¹ : d.ambient) * (Φ H * D) = Φ H * D * (↑g⁻¹ : d.ambient) := by
        rw [← (Units.mul_right_inj g), ← mul_assoc, Units.mul_inv, one_mul, ← mul_assoc, hgc'',
          mul_assoc, Units.mul_inv, mul_one]
      rw [hY₁']
      generalize Φ H * D = P at hΦY₀ hgc'' hgi ⊢
      calc P * ((g : d.ambient) * Φ Y₀ * (↑g⁻¹ : d.ambient))
          = (P * g) * Φ Y₀ * (↑g⁻¹ : d.ambient) := by simp only [mul_assoc]
        _ = g * (P * Φ Y₀) * (↑g⁻¹ : d.ambient) := by rw [← hgc'']; simp only [mul_assoc]
        _ = g * Φ Y₀ * (P * (↑g⁻¹ : d.ambient)) := by rw [hΦY₀]; simp only [mul_assoc]
        _ = g * Φ Y₀ * (↑g⁻¹ : d.ambient) * P := by rw [← hgi]; simp only [mul_assoc]
    have hDc : D * Φ Y₁ = Φ Y₁ * D := (d.commute_fixAmb_of_fixedSub_le hx hfu.ge Y₁).eq
    rw [mul_assoc, hDc, ← mul_assoc, ← mul_assoc] at h1
    have h2 : Φ H * Φ Y₁ = Φ Y₁ * Φ H :=
      (Units.mul_left_inj ((d.diag u : ↥d.G) : d.ambientˣ)).mp h1
    rw [← map_mul, ← map_mul] at h2
    exact d.fixAmb_injective hx h2

/-- **`ĵ(O, Z + Y₀) = ĵ(O', Y₀)` at `g = fixEmbed(h') · diag u`**: `jHat_eq_of_central_in` for
`G_g`, `𝔥 = 𝔤_g`, `𝔪 = Φ(𝔤'_{h'})` and `𝔷 = 𝔥 ∩ 𝔪^⊥`, with `x` and `h'` semisimple. The
hypotheses are `centralSummand_fixAmb`; `hnd𝔥`, `huniq` and `hopen` hold at the semisimple element
`g` (`isSS_fixEmbed_mul`, `restrictForm_lieCentralizer_nondegenerate`, `isOrbitMeasure_unique`,
`isOpen_setOf_isRegularSS_lieCentralizer`); `hG𝔪` is `conj_mem_map_lieCentralizer_fixAmb`. -/
theorem jHat_eq_of_central_fixAmb (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (h' : ↥(d').G)
    {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x)
    (huΓ : d.IsGammaElt u)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient))
    {O' : NilOrbit (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
      ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom)}
    {O : NilOrbit (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
      (lieCentralizer d.lie (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient))}
    (hOO' : (Subtype.val '' nilOrbitSet O : Set d.ambient) = Subtype.val '' nilOrbitSet O')
    (hμ' : ∃ μ, IsOrbitMeasure _ _ d.bilin ψ O' μ) (hj' : ∃ j, IsJHat _ _ d.bilin ψ O' j)
    {Z Y₀ : d.ambient}
    (hZ : Z ∈ (lieCentralizer d.lie
        (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)).toSubmodule ⊓
      d.bilin.orthogonal ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom).toSubmodule)
    (hY₀ : Y₀ ∈ (lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom)
    (hreg : IsRegularSS (lieCentralizer d.lie
      (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)) (Z + Y₀)) :
    jHat _ _ d.bilin ψ O (Z + Y₀) = jHat _ _ d.bilin ψ O' Y₀ := by
  have hgss := d.isSS_fixEmbed_mul hx h' hfu huΓ hss
  obtain ⟨hsum, hdisj, hcen, hssZ, horth, hnd𝔪⟩ :=
    d.centralSummand_fixAmb hx h' hu hfu huΓ hcent hss
  exact jHat_eq_of_central_in ψ hsum hdisj hcen hssZ horth
    (restrictForm_lieCentralizer_nondegenerate d _ hgss) hnd𝔪
    (fun g hg Y hY => d.conj_mem_map_lieCentralizer_fixAmb hx hxss h' hfu hcent hg hY)
    (fun O μ ν hμ hν => isOrbitMeasure_unique d ψ _ hgss O μ ν hμ hν)
    (isOpen_setOf_isRegularSS_lieCentralizer d _ hgss) hOO' hμ' hj' hZ hY₀ hreg

/-- **The group splitting at `g = fixEmbed(h') · diag u`**: for semisimple `x`, `u ∈ Γ(G,H)` with
`W'_u = W'_x` and `G_g ⊆ G_x`, every element of `G_g` is `fixEmbed(a') · s` with `a'` commuting with
`h'` and `s` commuting with the image of `Φ` and with `diag u`.

Write the element as `fixEmbed(a') · s` (`exists_fixEmbed_mul_of_commute_diag`). Commuting with `g`
gives `Φ(k) · s · diag u = diag u · s` for `k = (h' a')⁻¹ (a' h')`; so `Φ(k)` commutes with the
image of `Φ`, and `k = (r₁, r₂)` is a pair of scalars (`eq_algebraMap_of_commute_ι`). On `W` this
reads `u s₁ = r₁ s₁ u`: `P(s₁)` commutes with `P(u)` and fixes `W^u = W'_x` pointwise, so `s₁`
commutes with `u` (`commute_of_commute_specP_of_fixes`, the sign `det P(s₁)|_{W^{-u}}` is `1`
because `det P(s₁) = 1`); likewise on `V` with `incl u`. Hence `s` commutes with `diag u`,
`Φ(k) = 1` and `a'` commutes with `h'`. -/
theorem exists_fixEmbed_mul_of_commute_fixEmbed_mul
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (h' : ↥(d').G)
    {u : ↥(GSpin d.QW)} (hfu : fixedSub u = fixedSub x) (huΓ : d.IsGammaElt u)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    {g : ↥d.G} (hg : g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g) :
    ∃ a' : ↥(d').G, a' * h' = h' * a' ∧ ∃ s : ↥d.G, g = d.fixEmbed hx a' * s ∧
      (∀ b, Commute (((s : ↥d.G) : d.ambientˣ) : d.ambient) (Φ b)) ∧
        s * d.diag u = d.diag u * s := by
  obtain ⟨a', s, rfl, hs⟩ := d.exists_fixEmbed_mul_of_commute_diag hx hxss (hcent _ hg)
  have hDΦ := d.commute_fixAmb_of_fixedSub_le hx hfu.ge
  have hsH : s * d.fixEmbed hx h' = d.fixEmbed hx h' * s :=
    Subtype.ext (Units.ext (hs (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)).eq)
  have hDA : d.diag u * d.fixEmbed hx a' = d.fixEmbed hx a' * d.diag u :=
    Subtype.ext (Units.ext (hDΦ (((a' : ↥(d').G) : (d').ambientˣ) : (d').ambient)).eq)
  have e : d.fixEmbed hx (a' * h') * (s * d.diag u) =
      d.fixEmbed hx (h' * a') * (d.diag u * s) := by
    rw [map_mul, map_mul]
    simp only [mul_assoc] at hg ⊢
    rw [← mul_assoc (d.fixEmbed hx h') s, ← hsH, mul_assoc s, hg, ← mul_assoc (d.diag u), hDA,
      mul_assoc]
  set k : ↥(d').G := (h' * a')⁻¹ * (a' * h') with hk
  have hkey : d.fixEmbed hx k * (s * d.diag u) = d.diag u * s := by
    rw [hk, map_mul, map_inv, mul_assoc, e, ← mul_assoc, inv_mul_cancel, one_mul]
  set K : (d').ambient := (((k : ↥(d').G) : (d').ambientˣ) : (d').ambient) with hK
  set S : d.ambient := (((s : ↥d.G) : d.ambientˣ) : d.ambient) with hS
  set D : d.ambient := (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) with hD
  have hkey' : Φ K * (S * D) = D * S :=
    congrArg (fun q : ↥d.G => ((q : d.ambientˣ) : d.ambient)) hkey
  have hSD : IsUnit (S * D) := ((s * d.diag u : ↥d.G) : d.ambientˣ).isUnit
  have hKc : ∀ b, Commute (Φ K) (Φ b) := fun b => by
    have hbSD : Φ b * (S * D) = S * D * Φ b := by
      rw [← mul_assoc, ← (hs b).eq, mul_assoc, ← (hDΦ b).eq, ← mul_assoc]
    have hbDS : Φ b * (D * S) = D * S * Φ b := by
      rw [← mul_assoc, ← (hDΦ b).eq, mul_assoc, ← (hs b).eq, ← mul_assoc]
    refine hSD.mul_right_cancel ?_
    rw [mul_assoc, hbSD, ← mul_assoc, hkey', ← hbDS, ← hkey', mul_assoc]
  -- `k` is a pair of scalars
  have hinjW := map_injective_of_injective _ (injective_of_isNondeg (d.fixIsoW x) (d').nondeg)
  have hinjV := map_injective_of_injective _ (injective_of_isNondeg (d.fixIsoV hx) (d').nondeg_QV)
  have hK₁ : K.1 ∈ evenOdd (d').QW 0 := mem_evenOdd_zero_of_mem_GSpin ((d').fst k)
  have hK₂ : K.2 ∈ evenOdd (d').QV 0 := mem_evenOdd_zero_of_mem_GSpin ((d').snd k)
  obtain ⟨r₁, h₁⟩ := eq_algebraMap_of_commute_ι (d').nondeg hK₁ fun v => hinjW <| by
      have := congrArg Prod.fst (hKc (ι _ v, 0)).eq
      change CliffordAlgebra.map (d.fixIsoW x) K.1 * CliffordAlgebra.map (d.fixIsoW x) (ι _ v) =
        CliffordAlgebra.map (d.fixIsoW x) (ι _ v) * CliffordAlgebra.map (d.fixIsoW x) K.1 at this
      rw [map_mul, map_mul]
      exact this.symm
  obtain ⟨r₂, h₂⟩ := eq_algebraMap_of_commute_ι (d').nondeg_QV hK₂ fun v => hinjV <| by
      have := congrArg Prod.snd (hKc (0, ι _ v)).eq
      change CliffordAlgebra.map (d.fixIsoV hx) K.2 * CliffordAlgebra.map (d.fixIsoV hx) (ι _ v) =
        CliffordAlgebra.map (d.fixIsoV hx) (ι _ v) * CliffordAlgebra.map (d.fixIsoV hx) K.2 at this
      rw [map_mul, map_mul]
      exact this.symm
  -- the `W` component
  have hW : ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
      ((d.fst s : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = algebraMap F _ r₁ *
        (((d.fst s : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
          ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) := by
    have := congrArg Prod.fst hkey'
    change CliffordAlgebra.map (d.fixIsoW x) K.1 * (S.1 * D.1) = D.1 * S.1 at this
    change (K.1 = _) at h₁
    rw [h₁, AlgHom.commutes] at this
    exact this.symm
  have hcW : Commute (d.fst s) u := by
    refine commute_of_commute_specP_of_fixes d.nondeg u huΓ.1
      (commute_specP_of_mul_eq_algebraMap_mul hW).symm fun v hv => ?_
    obtain ⟨w, rfl⟩ := d.fixIsoW_surj x (hfu ▸ hv)
    refine specP_apply_eq_of_commute_ι ?_
    have h := congrArg Prod.fst (hs (ι _ w, 0)).eq
    simp only [Prod.fst_mul] at h
    change S.1 * CliffordAlgebra.map (d.fixIsoW x) (ι _ w) =
      CliffordAlgebra.map (d.fixIsoW x) (ι _ w) * S.1 at h
    rw [CliffordAlgebra.map_apply_ι] at h
    exact h
  -- the `V` component
  have hV : ((d.incl u : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) *
      ((d.snd s : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) = algebraMap F _ r₂ *
        (((d.snd s : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) *
          ((d.incl u : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) := by
    have := congrArg Prod.snd hkey'
    change CliffordAlgebra.map (d.fixIsoV hx) K.2 * (S.2 * D.2) = D.2 * S.2 at this
    change (K.2 = _) at h₂
    rw [h₂, AlgHom.commutes] at this
    exact this.symm
  have hcV : Commute (d.snd s) (d.incl u) := by
    refine commute_of_commute_specP_of_fixes d.nondeg_QV (d.incl u) (d.isSS_incl huΓ.1)
      (commute_specP_of_mul_eq_algebraMap_mul hV).symm fun v hv => ?_
    obtain ⟨w, z⟩ := v
    have hw : w ∈ fixedSub x := hfu ▸ (d.mem_fixedSub_incl_iff u w z).mp hv
    obtain ⟨w', rfl⟩ := d.fixIsoW_surj x hw
    have e' : ((d.fixIsoW x w', z) : d.V) = d.fixIsoV hx (w', z) := rfl
    rw [e']
    refine specP_apply_eq_of_commute_ι ?_
    have h := congrArg Prod.snd (hs (0, ι _ (w', z))).eq
    simp only [Prod.snd_mul] at h
    change S.2 * CliffordAlgebra.map (d.fixIsoV hx) (ι _ (w', z)) =
      CliffordAlgebra.map (d.fixIsoV hx) (ι _ (w', z)) * S.2 at h
    rw [CliffordAlgebra.map_apply_ι] at h
    exact h
  have hSDc : S * D = D * S := Prod.ext (congrArg Units.val (congrArg Subtype.val hcW.eq))
    (congrArg Units.val (congrArg Subtype.val hcV.eq))
  -- conclusion
  have hK1 : Φ K = 1 := by
    rw [← hSDc] at hkey'
    exact hSD.mul_right_cancel (hkey'.trans (one_mul _).symm)
  have hk1 : k = 1 := Subtype.ext (Units.ext ((d.fixAmb_injective hx) (hK1.trans (map_one _).symm)))
  refine ⟨a', ?_, s, rfl, hs, Subtype.ext (Units.ext hSDc)⟩
  rw [hk, inv_mul_eq_one] at hk1
  exact hk1.symm

end GGPData

end GSpinGGP
