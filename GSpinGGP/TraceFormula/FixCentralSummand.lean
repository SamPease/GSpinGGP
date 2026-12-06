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

With `toSubmodule_eq_inf_orthogonal_sup`, these are the hypotheses `hsum`, `hdisj`, `horth`, `hcen`,
`hss` and `hnd𝔪` of `jHat_eq_of_central_in` for `𝔷 = 𝔥 ∩ 𝔪^⊥` (Thesis §6.5 and Prop 12.1.1(i);
Beuzart-Plessis, Astérisque 418, §11.2).
-/

open CliffordAlgebra

namespace GSpinGGP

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

end GGPData

end GSpinGGP
