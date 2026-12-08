/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.FixLieCentralizer
import GSpinGGP.TraceFormula.GermExp
import GSpinGGP.TraceFormula.SelfDual
import GSpinGGP.TraceFormula.LuoTransfer
import GSpinGGP.TraceFormula.GermTranslate
import GSpinGGP.TraceFormula.JHatHomogeneous
import GSpinGGP.TraceFormula.JHatTransport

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
* `exists_isOrbitMeasure_isJHat_map_fixAmb`: orbit measures and `ĵ` exist on `(G_g, 𝔪)`, through a
  `CentralizerIso` with `(G'_x, 𝔤'_x)` at `h'`; `jHat_eq_of_central_fixAmb'` is then unconditional.
* `exists_centralizerIso_fixAmb`: a `CentralizerIso` from `(G_g, 𝔪)` (at `1`) to `(G'_{h'}, 𝔤'_{h'})`
  for the forms `b` and `2^k b'`, inverse to `Φ` on `𝔪`.
* `CentralizerIso.jHat_eq_jHat_nilScale`: across a `CentralizerIso` for `b` and `c b'`, then back
  to `b'`: `ĵ_b(O, X) = ĵ_{b'}(c · ι O, ι X)`.
* `mem_nilOrbitSet_centralizerIso_fixAmb`, `jHat_eq_jHat_nilScale_of_centralizerIso_fixAmb`: the
  orbit correspondence and the first chain below, for a given `CentralizerIso` inverting `Φ`.
* `jHat_eq_jHat_fixAmb`: the chain `ĵ_{𝔥, b}(O, Z + Φ(Y')) = ĵ_{𝔤'_{h'}, b'}(2^k E O', Y')
  = |2^k|_F^{δ/2} ĵ_{𝔤'_{h'}, b'}(E O', 2^k Y')` for `Z ∈ 𝔥 ∩ 𝔪^⊥`, with `E` the orbit bijection
  induced by `Φ⁻¹` and `δ` the dimension of `E O'`.
* `fixEmbed_diag`, `mem_map_of_isNilpotent_fixAmb`, `even_m_sub_fixDim`: at `h' = diag' y'`,
  `g = diag(μ(y') u)` and the nilpotent elements of `𝔥` lie in `𝔪`; `k` is even.

The group splitting, the `CentralizerIso` and the existence of orbit measures and `ĵ` on
`(G_g, Φ(𝔤'_{h'}))` use only the semisimplicity of `u`, not `u ∈ Γ(G,H)`; they are stated for
semisimple `u` (`…_of_isSS`), with the `Γ(G,H)` forms as corollaries. The other statements above
use `u ∈ Γ(G,H)`: for singular `u` the summand `𝔥 ∩ 𝔪^⊥` need not be central or semisimple.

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

section TransportScale

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type*} [NontriviallyNormedField F] [PAdicField F]
  {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]
  {A' : Type*} [Ring A'] [Algebra F A'] [TopologicalSpace A'] [Module.Finite F A']
  [IsModuleTopology F A']
  {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A} {b : LinearMap.BilinForm F A}
  {G' : Subgroup A'ˣ} {𝔤' : LieSubalgebra F A'} {b' : LinearMap.BilinForm F A'} {x : Aˣ} {y : A'ˣ}

/-- **Transport across a `CentralizerIso` for the forms `b` and `c b'`, then back to `b'`**:
`ĵ_{𝔤_x, b}(O, X) = ĵ_{𝔤'_y, b'}(c · ι O, ι X)` for `X` regular semisimple
(`CentralizerIso.jHat_map`, then `jHat_scale` for the central unit `c`). -/
theorem CentralizerIso.jHat_eq_jHat_nilScale {c : F}
    (ι : CentralizerIso G 𝔤 b G' 𝔤' (c • b') x y)
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤) (ψ : NontrivialAddChar F) (hc : c ≠ 0)
    (hG' : ∀ g ∈ grpCentralizer G' y, ∀ Y ∈ lieCentralizer 𝔤' (y : A'),
      (g : A') * Y * (↑g⁻¹ : A') ∈ lieCentralizer 𝔤' (y : A'))
    (hnd : (restrictForm (lieCentralizer 𝔤' (y : A')) b').Nondegenerate)
    (hopen : IsOpen {Z : ↥(lieCentralizer 𝔤' (y : A')) |
      IsRegularSS (lieCentralizer 𝔤' (y : A')) (Z : A')})
    (hu : ∀ O' μ ν, IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ O' μ →
      IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ O' ν → μ = ν)
    (O : NilOrbit (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)))
    (X : A) (hX : X ∈ lieCentralizer 𝔤 (x : A))
    (hXr : IsRegularSS (lieCentralizer 𝔤 (x : A)) X) :
    jHat (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)) b ψ O X =
      jHat (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ
        (nilScale (algebraMap F A' c) (Algebra.commutes c) (fun Y hY => by
          rw [← Algebra.smul_def]; exact LieSubalgebra.smul_mem _ _ hY) (ι.nilOrbitEquiv hG O))
        (ι.lin X) := by
  set 𝔫 := lieCentralizer 𝔤' (y : A')
  let v : A'ˣ := Units.map (algebraMap F A').toMonoidHom (Units.mk0 c hc)
  have hv1 : (v : A') = algebraMap F A' c := rfl
  have hv2 : ((v⁻¹ : A'ˣ) : A') = algebraMap F A' c⁻¹ := rfl
  have hvc : ∀ a : A', (v : A') * a = a * v := fun a => Algebra.commutes c a
  have hv𝔫 : ∀ Y ∈ 𝔫, (v : A') * Y ∈ 𝔫 := fun Y hY => by
    rw [hv1, ← Algebra.smul_def]; exact 𝔫.smul_mem c hY
  have hv𝔫' : ∀ Y ∈ 𝔫, ((v⁻¹ : A'ˣ) : A') * Y ∈ 𝔫 := fun Y hY => by
    rw [hv2, ← Algebra.smul_def]; exact 𝔫.smul_mem c⁻¹ hY
  have hform : scaleForm b' (v : A') = c • b' := LinearMap.ext₂ fun Y Z => by
    rw [scaleForm_apply, hv1, ← Algebra.smul_def, map_smul, LinearMap.smul_apply]
    rfl
  have hnd' : (restrictForm 𝔫 (c • b')).Nondegenerate :=
    hform ▸ restrictForm_scaleForm_nondegenerate v hv𝔫 hv𝔫' hnd
  have hu' : ∀ O₂ μ ν, IsOrbitMeasure (grpCentralizer G' y) 𝔫 (c • b') ψ O₂ μ →
      IsOrbitMeasure (grpCentralizer G' y) 𝔫 (c • b') ψ O₂ ν → μ = ν :=
    fun O₂ μ ν hμ hν => isOrbitMeasure_unique_smul_of_conj ψ hc hG' O₂
      (fun μ ν => hu O₂ μ ν) μ ν hμ hν
  have hX' : ι.lin X ∈ 𝔫 := ι.bijOn.mapsTo hX
  have hXr' : IsRegularSS 𝔫 (ι.lin X) := (ι.isRegularSS_iff X hX).mpr hXr
  rw [← ι.jHat_map hG ψ hnd' hopen hu' O X hX hXr]
  have hscale := jHat_scale (G := grpCentralizer G' y) ψ v hvc hv𝔫 hv𝔫'
    (fun Y Z => by rw [hv1, ← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul,
      LinearMap.smul_apply]) hnd hopen hu (ι.nilOrbitEquiv hG O) (ι.lin X) hX' hXr'
  rw [hform] at hscale
  exact hscale

end TransportScale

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
      (d').ambient)).map (Φ).toLieHom) d.bilin).IsRefl := fun X Y h => d.bilin_isRefl _ _ h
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

/-- **The shape of `𝔤_g ∩ Φ(𝔤'_{h'})^⊥`** at `g = fixEmbed(h') · diag u`, `u ∈ T_x`, `G_g ⊆ G_x`,
`h'` semisimple: every such `Z` is `Φ c + C` with `c` a pair of scalars and `C ∈ 𝔤` commuting with
the image of `Φ` and with `diag u`. Write `Z = Φ Y + C` (`exists_mem_lieCentralizer_fixAmb_sub`).
The scalar pair `c₀` of `C` lies in `𝔤'_{h'}`, and `b(Z, Φ Y') = 2^k b'(Y + c₀, Y')` for all `Y'`
(`bilin_fixAmb`, `bilin_fixAmb_of_commute`), so `Y = -c₀` by nondegeneracy on `𝔤'_{h'}`
(`restrictForm_lieCentralizer_nondegenerate`). No hypothesis on `u` beyond `u ∈ T_x` is used. -/
theorem exists_eq_add_of_mem_inf_orthogonal_fixAmb (h' : ↥(d').G) {u : ↥(GSpin d.QW)}
    (hu : u ∈ d.torusOf x)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) {Z : d.ambient}
    (hZ : Z ∈ (lieCentralizer d.lie
        (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)).toSubmodule ⊓
      d.bilin.orthogonal ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom).toSubmodule) :
    ∃ r₁ r₂ : F, ∃ C : d.ambient, C ∈ d.lie ∧ (∀ b, Commute C (Φ b)) ∧
      Commute C (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) ∧
      Z = Φ (algebraMap F _ r₁, algebraMap F _ r₂) + C := by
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
  refine ⟨-scalarTrace d.QW C.1, -scalarTrace d.QV C.2, C, hC, hCb, hCu, ?_⟩
  rw [map_neg, map_neg, ← Prod.neg_mk, ← hcdef, ← hYeq, hCdef, add_sub_cancel]

/-- Every element of `𝔤_g ∩ Φ(𝔤'_{h'})^⊥` commutes with the image of `Φ`
(`exists_eq_add_of_mem_inf_orthogonal_fixAmb`: a central scalar pair plus an element commuting with
the image). -/
theorem commute_fixAmb_of_mem_inf_orthogonal (h' : ↥(d').G) {u : ↥(GSpin d.QW)}
    (hu : u ∈ d.torusOf x)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) {Z : d.ambient}
    (hZ : Z ∈ (lieCentralizer d.lie
        (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)).toSubmodule ⊓
      d.bilin.orthogonal ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom).toSubmodule) (b : (d').ambient) :
    Commute Z (Φ b) := by
  obtain ⟨r₁, r₂, C, -, hCb, -, rfl⟩ :=
    d.exists_eq_add_of_mem_inf_orthogonal_fixAmb hx h' hu hcent hss hZ
  refine Commute.add_left ?_ (hCb b)
  refine Commute.map ?_ Φ
  exact Prod.ext (Algebra.commute_algebraMap_left r₁ b.1).eq
    (Algebra.commute_algebraMap_left r₂ b.2).eq

/-- **`hss` at `g = fixEmbed(h') · diag u`**: every element `Z` of `𝔤_g ∩ Φ(𝔤'_{h'})^⊥` is
semisimple, for `u ∈ Γ(G,H)`: `Z = Φ c + C` with `c` a scalar pair and `C ∈ 𝔤` commuting with the
image of `Φ` and with `diag u` (`exists_eq_add_of_mem_inf_orthogonal_fixAmb`), a sum of commuting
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
  obtain ⟨r₁, r₂, C, hC, hCb, hCu, rfl⟩ :=
    d.exists_eq_add_of_mem_inf_orthogonal_fixAmb hx h' hu hcent hss hZ
  have hcss : IsSS F ((algebraMap F _ r₁, algebraMap F _ r₂) : (d').ambient) :=
    isSS_prod (isSS_algebraMap _) (isSS_algebraMap _)
  exact isSS_add_of_commute (hCb _).symm (isSS_algHom _ hcss)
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

/-- **The group splitting at `g = fixEmbed(h') · diag u`**: for semisimple `x`, semisimple `u` with
`W'_u = W'_x` and `G_g ⊆ G_x`, every element of `G_g` is `fixEmbed(a') · s` with `a'` commuting with
`h'` and `s` commuting with the image of `Φ` and with `diag u`.

Write the element as `fixEmbed(a') · s` (`exists_fixEmbed_mul_of_commute_diag`). Commuting with `g`
gives `Φ(k) · s · diag u = diag u · s` for `k = (h' a')⁻¹ (a' h')`; so `Φ(k)` commutes with the
image of `Φ`, and `k = (r₁, r₂)` is a pair of scalars (`eq_algebraMap_of_commute_ι`). On `W` this
reads `u s₁ = r₁ s₁ u`: `P(s₁)` commutes with `P(u)` and fixes `W^u = W'_x` pointwise, so `s₁`
commutes with `u` (`commute_of_commute_specP_of_fixes`, the sign `det P(s₁)|_{W^{-u}}` is `1`
because `det P(s₁) = 1`); likewise on `V` with `incl u`. Hence `s` commutes with `diag u`,
`Φ(k) = 1` and `a'` commutes with `h'`. -/
theorem exists_fixEmbed_mul_of_commute_fixEmbed_mul_of_isSS
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (h' : ↥(d').G)
    {u : ↥(GSpin d.QW)} (hfu : fixedSub u = fixedSub x)
    (huss : IsSS F ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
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
    refine commute_of_commute_specP_of_fixes d.nondeg u huss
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
    refine commute_of_commute_specP_of_fixes d.nondeg_QV (d.incl u) (d.isSS_incl huss)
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

/-- `exists_fixEmbed_mul_of_commute_fixEmbed_mul_of_isSS` for `u ∈ Γ(G,H)`. -/
theorem exists_fixEmbed_mul_of_commute_fixEmbed_mul
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (h' : ↥(d').G)
    {u : ↥(GSpin d.QW)} (hfu : fixedSub u = fixedSub x) (huΓ : d.IsGammaElt u)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    {g : ↥d.G} (hg : g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g) :
    ∃ a' : ↥(d').G, a' * h' = h' * a' ∧ ∃ s : ↥d.G, g = d.fixEmbed hx a' * s ∧
      (∀ b, Commute (((s : ↥d.G) : d.ambientˣ) : d.ambient) (Φ b)) ∧
        s * d.diag u = d.diag u * s :=
  d.exists_fixEmbed_mul_of_commute_fixEmbed_mul_of_isSS hx hxss h' hfu huΓ.1 hcent hg

/-- `exists_fixEmbed_mul_of_commute_fixEmbed_mul_of_isSS` for `g ∈ G_g` as a unit of the ambient
algebra. -/
theorem exists_units_of_mem_grpCentralizer_fixEmbed_mul_of_isSS
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (h' : ↥(d').G)
    {u : ↥(GSpin d.QW)} (hfu : fixedSub u = fixedSub x)
    (huss : IsSS F ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    {g : d.ambientˣ} (hg : g ∈ grpCentralizer d.G
      ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ)) :
    ∃ a : (d').ambientˣ, a ∈ grpCentralizer (d').G ((h' : ↥(d').G) : (d').ambientˣ) ∧
      ∃ s : d.ambient, (g : d.ambient) = Φ (a : (d').ambient) * s ∧ ∀ b, Commute s (Φ b) := by
  obtain ⟨hgG, hgc⟩ := Subgroup.mem_inf.mp hg
  have hg' : (⟨g, hgG⟩ : ↥d.G) * (d.fixEmbed hx h' * d.diag u) =
      (d.fixEmbed hx h' * d.diag u) * ⟨g, hgG⟩ :=
    Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp hgc).eq
  obtain ⟨a', ha', s, e, hs, -⟩ :=
    d.exists_fixEmbed_mul_of_commute_fixEmbed_mul_of_isSS hx hxss h' hfu huss hcent hg'
  refine ⟨(a' : (d').ambientˣ), Subgroup.mem_inf.mpr ⟨a'.property,
    Subgroup.mem_centralizer_singleton_iff.mpr (congrArg Subtype.val ha')⟩,
    (((s : ↥d.G) : d.ambientˣ) : d.ambient), ?_, hs⟩
  exact congrArg (fun q : ↥d.G => ((q : d.ambientˣ) : d.ambient)) e


/-- `exists_units_of_mem_grpCentralizer_fixEmbed_mul_of_isSS` for `u ∈ Γ(G,H)`. -/
theorem exists_units_of_mem_grpCentralizer_fixEmbed_mul
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (h' : ↥(d').G)
    {u : ↥(GSpin d.QW)} (hfu : fixedSub u = fixedSub x) (huΓ : d.IsGammaElt u)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    {g : d.ambientˣ} (hg : g ∈ grpCentralizer d.G
      ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ)) :
    ∃ a : (d').ambientˣ, a ∈ grpCentralizer (d').G ((h' : ↥(d').G) : (d').ambientˣ) ∧
      ∃ s : d.ambient, (g : d.ambient) = Φ (a : (d').ambient) * s ∧ ∀ b, Commute s (Φ b) :=
  d.exists_units_of_mem_grpCentralizer_fixEmbed_mul_of_isSS hx hxss h' hfu huΓ.1 hcent hg

set_option maxHeartbeats 400000 in
-- the heartbeats are spent on one anonymous `CentralizerIso` instance (two ambient algebras)
open Classical in
/-- **The descent data `(G_g, Φ(𝔤'_{h'}))` at `1` and `(G'_x, 𝔤'_x)` at `h'` are isomorphic**, for
the forms `b` and `2^k b'` (`k = dim W − dim W'_x`): a `CentralizerIso` whose linear map is a left
inverse of `Φ`. On Lie algebras `bilin_fixAmb`, `map_expA_of_leftInverse`; on groups `g ↦ a'`, with
`g = fixEmbed(a') · s` as in `exists_fixEmbed_mul_of_commute_fixEmbed_mul` (any such choice:
conjugation by `g` on `Φ(𝔤'_{h'})` is conjugation by `a'`), taking `a'` itself on
`fixEmbed(G'_{h'})`. -/
theorem exists_centralizerIso_fixAmb_of_isSS
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (h' : ↥(d').G)
    {u : ↥(GSpin d.QW)} (hfu : fixedSub u = fixedSub x)
    (huss : IsSS F ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g) :
    ∃ ι : CentralizerIso
        (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
        ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
          (d').ambient)).map (Φ).toLieHom) d.bilin (d').G (d').lie
        (((2 : F) ^ (d.m - d.fixDim x)) • (d').bilin) 1 ((h' : ↥(d').G) : (d').ambientˣ),
      ∀ Y, ι.lin (Φ Y) = Y := by
  set G₀ := grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) with hG₀
  set H : (d').ambientˣ := ((h' : ↥(d').G) : (d').ambientˣ) with hH
  set 𝔫 := lieCentralizer (d').lie (H : (d').ambient) with h𝔫
  set 𝔪 := 𝔫.map (Φ).toLieHom with h𝔪
  set c : F := 2 ^ (d.m - d.fixDim x) with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ two_ne_zero
  have hinj := d.fixAmb_injective hx
  obtain ⟨r, hr⟩ := (Φ).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  have hrΦ : ∀ Y, r (Φ Y) = Y := fun Y => LinearMap.congr_fun hr Y
  have hΦ𝔪 : ∀ Y ∈ 𝔫, Φ Y ∈ 𝔪 := fun Y hY => (LieSubalgebra.mem_map _ _ _).mpr ⟨Y, hY, rfl⟩
  have h1 : ∀ X, X ∈ lieCentralizer 𝔪 ((1 : d.ambientˣ) : d.ambient) ↔ X ∈ 𝔪 :=
    fun X => mem_lieCentralizer_units_one
  have hex : ∀ {X}, X ∈ lieCentralizer 𝔪 ((1 : d.ambientˣ) : d.ambient) → ∃ Y ∈ 𝔫, Φ Y = X :=
    fun hX => by
      obtain ⟨Y, hY, e⟩ := (LieSubalgebra.mem_map _ _ _).mp ((h1 _).mp hX)
      exact ⟨Y, hY, e⟩
  have hD : ∀ b, Commute (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) (Φ b) :=
    d.commute_fixAmb_of_fixedSub_le hx hfu.ge
  have hL1 := fun g hg =>
    d.exists_units_of_mem_grpCentralizer_fixEmbed_mul_of_isSS hx hxss h' hfu huss hcent (g := g) hg
  let grp : d.ambientˣ → (d').ambientˣ := fun g =>
    if h₁ : ∃ a : (d').ambientˣ, a ∈ grpCentralizer (d').G H ∧
        (g : d.ambient) = Φ (a : (d').ambient) then h₁.choose
    else if h₂ : g ∈ G₀ then (hL1 g h₂).choose else 1
  have hgrp : ∀ g ∈ G₀, grp g ∈ grpCentralizer (d').G H ∧ ∃ s : d.ambient,
      (g : d.ambient) = Φ (grp g : (d').ambient) * s ∧ ∀ b, Commute s (Φ b) := by
    intro g hg
    by_cases h₁ : ∃ a : (d').ambientˣ, a ∈ grpCentralizer (d').G H ∧
        (g : d.ambient) = Φ (a : (d').ambient)
    · have e : grp g = h₁.choose := dite_eq_left h₁
      rw [e]
      exact ⟨h₁.choose_spec.1, 1, by rw [mul_one]; exact h₁.choose_spec.2,
        fun b => Commute.one_left _⟩
    · have e : grp g = (hL1 g hg).choose := (dite_eq_right h₁).trans (dite_eq_left hg)
      rw [e]
      exact (hL1 g hg).choose_spec
  have hconj : ∀ g ∈ G₀, ∀ Y, (g : d.ambient) * Φ Y * (↑g⁻¹ : d.ambient) =
      Φ ((grp g : (d').ambient) * Y * (↑(grp g)⁻¹ : (d').ambient)) := by
    intro g hg Y
    obtain ⟨-, s, hs, hsc⟩ := hgrp g hg
    set a : (d').ambient := (grp g : (d').ambient)
    set ai : (d').ambient := (↑(grp g)⁻¹ : (d').ambient)
    have hai : ai * a = 1 := Units.inv_mul _
    have e2 : Φ (a * Y * ai) * Φ a = Φ (a * Y) := by
      rw [← map_mul, mul_assoc (a * Y), hai, mul_one]
    have hkey : (g : d.ambient) * Φ Y = Φ (a * Y * ai) * g := by
      rw [hs, mul_assoc (Φ a) s, (hsc Y).eq, ← mul_assoc (Φ a), ← map_mul,
        ← mul_assoc (Φ (a * Y * ai)) (Φ a) s, e2]
    rw [hkey, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨
    { lin := r
      bijOn := by
        refine ⟨fun X hX => ?_, fun X hX X' hX' e => ?_, fun Y hY => ?_⟩
        · obtain ⟨Y, hY, rfl⟩ := hex hX
          change r (Φ Y) ∈ 𝔫
          rw [hrΦ]; exact hY
        · obtain ⟨Y, -, rfl⟩ := hex hX
          obtain ⟨Y', -, rfl⟩ := hex hX'
          change r (Φ Y) = r (Φ Y') at e
          rw [hrΦ, hrΦ] at e
          rw [e]
        · exact ⟨Φ Y, (h1 _).mpr (hΦ𝔪 Y hY), hrΦ Y⟩
      map_commutator := fun X hX X' hX' => by
        obtain ⟨Y, -, rfl⟩ := hex hX
        obtain ⟨Y', -, rfl⟩ := hex hX'
        rw [← map_mul, ← map_mul, ← map_sub, hrΦ, hrΦ, hrΦ]
      map_bilin := fun X hX X' hX' => by
        obtain ⟨Y, -, rfl⟩ := hex hX
        obtain ⟨Y', -, rfl⟩ := hex hX'
        rw [hrΦ, hrΦ, d.bilin_fixAmb hx, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
      isNilpotent_iff := fun X hX => by
        obtain ⟨Y, -, rfl⟩ := hex hX
        rw [hrΦ]
        exact (IsNilpotent.map_iff hinj).symm
      isRegularSS_iff := fun X hX => by
        obtain ⟨Y, hY, rfl⟩ := hex hX
        rw [hrΦ, Units.val_one, lieCentralizer_one]
        have hc' : ∀ Z, Φ Z ∈ lieCentralizer 𝔪 (Φ Y) ↔ Z ∈ lieCentralizer 𝔫 Y := fun Z => by
          rw [mem_lieCentralizer, mem_lieCentralizer]
          refine ⟨fun ⟨hZ, hZc⟩ => ⟨?_, hinj (by rw [map_mul, map_mul]; exact hZc)⟩,
            fun ⟨hZ, hZc⟩ => ⟨hΦ𝔪 Z hZ, by rw [← map_mul, ← map_mul, hZc]⟩⟩
          obtain ⟨Z', hZ', e⟩ := (LieSubalgebra.mem_map _ _ _).mp hZ
          rw [← hinj e]; exact hZ'
        have hex' : ∀ {W}, W ∈ lieCentralizer 𝔪 (Φ Y) → ∃ Z, Φ Z = W := fun hW => by
          obtain ⟨Z, -, e⟩ := (LieSubalgebra.mem_map _ _ _).mp (mem_lieCentralizer.mp hW).1
          exact ⟨Z, e⟩
        unfold IsRegularSS
        rw [isLieAbelian_iff_forall_commute, isLieAbelian_iff_forall_commute]
        refine and_congr ⟨fun h => isSS_algHom Φ h, fun h => isSS_of_isSS_algHom Φ hinj h⟩
          ⟨fun h W₁ hW₁ W₂ hW₂ => ?_, fun h Z₁ hZ₁ Z₂ hZ₂ => ?_⟩
        · obtain ⟨Z₁, rfl⟩ := hex' hW₁
          obtain ⟨Z₂, rfl⟩ := hex' hW₂
          rw [← map_mul, ← map_mul, h Z₁ ((hc' Z₁).mp hW₁) Z₂ ((hc' Z₂).mp hW₂)]
        · exact hinj (by rw [map_mul, map_mul]; exact h _ ((hc' Z₁).mpr hZ₁) _ ((hc' Z₂).mpr hZ₂))
      map_orbitMap := by
        have hexp : ∀ Z, Φ (expA F Z) = expA F (Φ Z) := fun Z =>
          map_expA_of_leftInverse (Φ).toLinearMap r (fun n => map_pow Φ _ n) (fun n => hrΦ _)
        refine ⟨Set.univ, Filter.univ_mem, fun X hX X' hX' _ => ?_⟩
        obtain ⟨Y, -, rfl⟩ := hex hX
        obtain ⟨Y', -, rfl⟩ := hex hX'
        unfold orbitMap
        rw [hrΦ, hrΦ, ← map_neg, ← hexp, ← hexp, ← map_mul, ← map_mul, hrΦ]
      grp := grp
      grp_mapsTo := fun g hg => by
        rw [SetLike.mem_coe, grpCentralizer_one] at hg
        exact (hgrp g hg).1
      grp_surjOn := fun a ha => by
        have ha' := Subgroup.mem_inf.mp ha
        set g : d.ambientˣ := ((d.fixEmbed hx ⟨a, ha'.1⟩ : ↥d.G) : d.ambientˣ) with hg
        have hgΦ : (g : d.ambient) = Φ (a : (d').ambient) := rfl
        have haH : (a : (d').ambient) * H = H * a :=
          congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp ha'.2).eq
        have hgG₀ : g ∈ G₀ := by
          refine Subgroup.mem_inf.mpr ⟨(d.fixEmbed hx ⟨a, ha'.1⟩).property,
            Subgroup.mem_centralizer_singleton_iff.mpr (Units.ext ?_)⟩
          change (g : d.ambient) * (Φ (H : (d').ambient) *
            (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)) =
            Φ (H : (d').ambient) * (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) * g
          rw [hgΦ, ← mul_assoc, ← map_mul, haH, map_mul, mul_assoc, mul_assoc, (hD _).eq]
        refine ⟨g, by rw [SetLike.mem_coe, grpCentralizer_one]; exact hgG₀, ?_⟩
        have h₁ : ∃ a₁ : (d').ambientˣ, a₁ ∈ grpCentralizer (d').G H ∧
            (g : d.ambient) = Φ (a₁ : (d').ambient) := ⟨a, ha, hgΦ⟩
        have e : grp g = h₁.choose := dite_eq_left h₁
        rw [e]
        exact Units.ext (hinj (h₁.choose_spec.2.symm.trans hgΦ))
      map_conj := fun g hg X hX => by
        rw [grpCentralizer_one] at hg
        obtain ⟨Y, -, rfl⟩ := hex hX
        change r ((g : d.ambient) * Φ Y * (↑g⁻¹ : d.ambient)) =
          (grp g : (d').ambient) * r (Φ Y) * (↑(grp g)⁻¹ : (d').ambient)
        rw [hconj g hg Y, hrΦ, hrΦ] }, hrΦ⟩

/-- `exists_centralizerIso_fixAmb_of_isSS` for `u ∈ Γ(G,H)`. -/
theorem exists_centralizerIso_fixAmb
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (h' : ↥(d').G)
    {u : ↥(GSpin d.QW)} (hfu : fixedSub u = fixedSub x) (huΓ : d.IsGammaElt u)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g) :
    ∃ ι : CentralizerIso
        (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
        ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
          (d').ambient)).map (Φ).toLieHom) d.bilin (d').G (d').lie
        (((2 : F) ^ (d.m - d.fixDim x)) • (d').bilin) 1 ((h' : ↥(d').G) : (d').ambientˣ),
      ∀ Y, ι.lin (Φ Y) = Y :=
  d.exists_centralizerIso_fixAmb_of_isSS hx hxss h' hfu huΓ.1 hcent

set_option maxHeartbeats 400000 in
-- the heartbeats are spent on one anonymous `CentralizerIso` instance (two ambient algebras)
open Classical in
/-- **Orbit measures and `ĵ` exist on `(G_g, Φ(𝔤'_{h'}))`** at `g = fixEmbed(h') · diag u`, for the
trace form of `d`. `(G_g, Φ(𝔤'_{h'}))` at `1` and `(G'_x, 𝔤'_x)` at `h'` are isomorphic descent data
for the forms `b` and `2^k b'` (`CentralizerIso`): on Lie algebras a linear left inverse of `Φ`
(`bilin_fixAmb`, `map_expA_of_leftInverse`); on groups `g ↦ a'`, with `g = fixEmbed(a') · s` as in
`exists_fixEmbed_mul_of_commute_fixEmbed_mul` (any such choice: conjugation by `g` on `Φ(𝔤'_{h'})`
is conjugation by `a'`), taking `a'` itself on `fixEmbed(G'_{h'})`. Existence at `(d', h')` is
`hc_exists_isOrbitMeasure_isJHat`; it passes to `2^k b'` (`exists_isOrbitMeasure_isJHat_smul`) and
then across the isomorphism (`CentralizerIso.exists_isOrbitMeasure_isJHat_iff`). -/
theorem exists_isOrbitMeasure_isJHat_map_fixAmb_of_isSS (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (h' : ↥(d').G)
    {u : ↥(GSpin d.QW)} (hfu : fixedSub u = fixedSub x)
    (huss : IsSS F ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient))
    (O : NilOrbit (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
      ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom)) :
    (∃ μ, IsOrbitMeasure _ _ d.bilin ψ O μ) ∧ ∃ j, IsJHat _ _ d.bilin ψ O j := by
  revert O
  set G₀ := grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) with hG₀
  set H : (d').ambientˣ := ((h' : ↥(d').G) : (d').ambientˣ) with hH
  set 𝔫 := lieCentralizer (d').lie (H : (d').ambient) with h𝔫
  set 𝔪 := 𝔫.map (Φ).toLieHom with h𝔪
  set c : F := 2 ^ (d.m - d.fixDim x) with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ two_ne_zero
  have hG𝔪 : ∀ g ∈ G₀, ∀ Y ∈ 𝔪, (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈ 𝔪 :=
    fun g hg Y hY => d.conj_mem_map_lieCentralizer_fixAmb hx hxss h' hfu hcent hg hY
  obtain ⟨ι, -⟩ := d.exists_centralizerIso_fixAmb_of_isSS hx hxss h' hfu huss hcent
  -- existence at `(d', h')`, for `2^k b'`
  have hGd' : ∀ g ∈ (d').G, ∀ Y ∈ (d').lie, (g : (d').ambient) * Y * (↑g⁻¹ : (d').ambient) ∈
      (d').lie := (d').conj_mem_lie_of_mem
  have hG𝔫 : ∀ g ∈ grpCentralizer (d').G H, ∀ Y ∈ 𝔫,
      (g : (d').ambient) * Y * (↑g⁻¹ : (d').ambient) ∈ 𝔫 :=
    fun _ hg _ hY => conj_mem_lieCentralizer hGd' hg hY
  have hu' : ∀ O' μ ν, IsOrbitMeasure (grpCentralizer (d').G H) 𝔫 (c • (d').bilin) ψ O' μ →
      IsOrbitMeasure (grpCentralizer (d').G H) 𝔫 (c • (d').bilin) ψ O' ν → μ = ν :=
    fun O' μ ν hμ hν => isOrbitMeasure_unique_smul_of_conj ψ hc0 hG𝔫 O'
      (fun μ ν => isOrbitMeasure_unique (d') ψ h' hss O' μ ν) μ ν hμ hν
  have hex' : ∀ O', (∃ μ, IsOrbitMeasure (grpCentralizer (d').G H) 𝔫 (c • (d').bilin) ψ O' μ) ∧
      ∃ j, IsJHat (grpCentralizer (d').G H) 𝔫 (c • (d').bilin) ψ O' j := fun O' =>
    exists_isOrbitMeasure_isJHat_smul ψ hc0 hG𝔫
      (restrictForm_lieCentralizer_nondegenerate (d') h' hss) O'
      (fun μ ν => isOrbitMeasure_unique (d') ψ h' hss O' μ ν)
      (hc_exists_isOrbitMeasure_isJHat (d') ψ h' hss O')
  -- across the isomorphism, then back to `(G_g, 𝔪)`
  intro O
  have hG1 : grpCentralizer G₀ 1 = G₀ := grpCentralizer_one G₀
  have h𝔪1 : lieCentralizer 𝔪 ((1 : d.ambientˣ) : d.ambient) = 𝔪 := by
    ext X; exact mem_lieCentralizer_units_one
  set O₁ := (nilOrbitCongr hG1 h𝔪1).symm O with hO₁
  have hsrc := (ι.exists_isOrbitMeasure_isJHat_iff hG𝔪 ψ hu' O₁).mp (hex' _)
  have := (exists_isOrbitMeasure_nilOrbitCongr_iff hG1 h𝔪1 d.bilin ψ O₁).mpr hsrc
  rwa [hO₁, Equiv.apply_symm_apply] at this

/-- `exists_isOrbitMeasure_isJHat_map_fixAmb_of_isSS` for `u ∈ Γ(G,H)`. -/
theorem exists_isOrbitMeasure_isJHat_map_fixAmb (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (h' : ↥(d').G)
    {u : ↥(GSpin d.QW)} (hfu : fixedSub u = fixedSub x) (huΓ : d.IsGammaElt u)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient))
    (O : NilOrbit (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
      ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom)) :
    (∃ μ, IsOrbitMeasure _ _ d.bilin ψ O μ) ∧ ∃ j, IsJHat _ _ d.bilin ψ O j :=
  d.exists_isOrbitMeasure_isJHat_map_fixAmb_of_isSS hx ψ hxss h' hfu huΓ.1 hcent hss O

set_option maxHeartbeats 400000 in
-- matching the existence statement against the hypotheses of `jHat_eq_of_central_fixAmb`
/-- **`ĵ(O, Z + Y₀) = ĵ(O', Y₀)` at `g = fixEmbed(h') · diag u`**, unconditionally:
`jHat_eq_of_central_fixAmb` with the existence on `(G_g, Φ(𝔤'_{h'}))` from
`exists_isOrbitMeasure_isJHat_map_fixAmb`. -/
theorem jHat_eq_of_central_fixAmb' (ψ : NontrivialAddChar F)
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
  obtain ⟨hμ', hj'⟩ := d.exists_isOrbitMeasure_isJHat_map_fixAmb hx ψ hxss h' hfu huΓ hcent hss O'
  exact d.jHat_eq_of_central_fixAmb hx ψ hxss h' hu hfu huΓ hcent hss hOO' hμ' hj' hZ hY₀ hreg

/-- The orbit bijection `Nil(G_g, 𝔪) ≃ Nil(G'_{h'}, 𝔤'_{h'})` induced by a `CentralizerIso`
inverting `Φ` sends the orbit of `Φ(Y)` to that of `Y`. -/
theorem mem_nilOrbitSet_centralizerIso_fixAmb {h' : ↥(d').G} {u : ↥(GSpin d.QW)}
    (ι : CentralizerIso (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
      ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom) d.bilin (d').G (d').lie
      (((2 : F) ^ (d.m - d.fixDim x)) • (d').bilin) 1 ((h' : ↥(d').G) : (d').ambientˣ))
    (hι : ∀ Y, ι.lin (Φ Y) = Y)
    (hG𝔪 : ∀ g ∈ grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ),
      ∀ Y ∈ (lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom, (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈
      (lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom)
    (hG1 : grpCentralizer (grpCentralizer d.G
      ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ)) 1 =
      grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
    (h𝔪1 : lieCentralizer ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom) ((1 : d.ambientˣ) : d.ambient) =
      (lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom)
    (O' : NilOrbit (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
      ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom))
    (Y : (d').ambient) (hY : Y ∈ lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
      (d').ambient))
    (hYO : Φ Y ∈ (Subtype.val '' nilOrbitSet O' : Set d.ambient)) :
    Y ∈ (Subtype.val '' nilOrbitSet
      (((nilOrbitCongr hG1 h𝔪1).symm.trans (ι.nilOrbitEquiv hG𝔪)) O') : Set _) := by
  obtain ⟨⟨X, hX⟩, ⟨hXn, hXO⟩, hXv⟩ := hYO
  change X = Φ Y at hXv
  subst hXv hXO
  have hX1 : Φ Y ∈ lieCentralizer ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
      (d').ambient)).map (Φ).toLieHom) ((1 : d.ambientˣ) : d.ambient) := by
    rw [h𝔪1]; exact hX
  have e1 : (nilOrbitCongr hG1 h𝔪1).symm (Quotient.mk _ ⟨Φ Y, hX, hXn⟩) =
      Quotient.mk _ ⟨Φ Y, hX1, hXn⟩ :=
    (Equiv.symm_apply_eq _).mpr (nilOrbitCongr_mk hG1 h𝔪1 ⟨Φ Y, hX1, hXn⟩).symm
  have hYn : IsNilpotent Y := (IsNilpotent.map_iff (d.fixAmb_injective hx)).mp hXn
  refine ⟨⟨Y, hY⟩, ⟨hYn, ?_⟩, rfl⟩
  refine Eq.trans ?_ (congrArg (ι.nilOrbitEquiv hG𝔪) e1).symm
  change _ = ι.nilOrbitMap (Quotient.mk _ ⟨Φ Y, hX1, hXn⟩)
  rw [CentralizerIso.nilOrbitMap_mk]
  refine congrArg (Quotient.mk _) (Subtype.ext ?_)
  change Y = ι.lin (Φ Y)
  rw [hι]

set_option maxHeartbeats 400000 in
-- the statement unifies several large centralizer types of the two ambient algebras
/-- **Chain (a) for a given `CentralizerIso` inverting `Φ`**: `ĵ_{𝔥, b}(O, Z + Φ(Y')) =
ĵ_{𝔤'_{h'}, b'}(c · E O', Y')` (`jHat_eq_of_central_fixAmb'`, `jHat_nilOrbitCongr`,
`CentralizerIso.jHat_eq_jHat_nilScale`). -/
theorem jHat_eq_jHat_nilScale_of_centralizerIso_fixAmb (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (h' : ↥(d').G)
    {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x)
    (huΓ : d.IsGammaElt u)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient))
    (ι : CentralizerIso (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
      ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom) d.bilin (d').G (d').lie
      (((2 : F) ^ (d.m - d.fixDim x)) • (d').bilin) 1 ((h' : ↥(d').G) : (d').ambientˣ))
    (hι : ∀ Y, ι.lin (Φ Y) = Y)
    (hG𝔪 : ∀ g ∈ grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ),
      ∀ Y ∈ (lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom, (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈
      (lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom)
    (hG1 : grpCentralizer (grpCentralizer d.G
      ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ)) 1 =
      grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
    (h𝔪1 : lieCentralizer ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom) ((1 : d.ambientˣ) : d.ambient) =
      (lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom)
    {O : NilOrbit (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
      (lieCentralizer d.lie (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient))}
    {O' : NilOrbit (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
      ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom)}
    (hOO' : (Subtype.val '' nilOrbitSet O : Set d.ambient) = Subtype.val '' nilOrbitSet O')
    {Z Y' : _}
    (hZ : Z ∈ (lieCentralizer d.lie
        (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)).toSubmodule ⊓
      d.bilin.orthogonal ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom).toSubmodule)
    (hY' : Y' ∈ lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient))
    (hreg' : IsRegularSS (lieCentralizer (d').lie
      (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) Y')
    (hreg : IsRegularSS (lieCentralizer d.lie
      (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)) (Z + Φ Y')) :
    jHat _ _ d.bilin ψ O (Z + Φ Y') =
      jHat (grpCentralizer (d').G ((h' : ↥(d').G) : (d').ambientˣ))
        (lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) (d').bilin ψ
        (nilScale (algebraMap F (d').ambient ((2 : F) ^ (d.m - d.fixDim x))) (Algebra.commutes _)
          (fun Y hY => by
          rw [← Algebra.smul_def]; exact LieSubalgebra.smul_mem _ _ hY)
          (((nilOrbitCongr hG1 h𝔪1).symm.trans (ι.nilOrbitEquiv hG𝔪)) O')) Y' := by
  have hΦ𝔪 : ∀ Y ∈ lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient),
      Φ Y ∈ (lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom := fun Y hY =>
    (LieSubalgebra.mem_map _ _ _).mpr ⟨Y, hY, rfl⟩
  rw [d.jHat_eq_of_central_fixAmb' hx ψ hxss h' hu hfu huΓ hcent hss hOO' hZ (hΦ𝔪 Y' hY')
    hreg]
  set O₁ := (nilOrbitCongr hG1 h𝔪1).symm O' with hO₁
  have e2 : O' = nilOrbitCongr hG1 h𝔪1 O₁ := by rw [hO₁, Equiv.apply_symm_apply]
  rw [e2, jHat_nilOrbitCongr hG1 h𝔪1]
  have hX1 : Φ Y' ∈ lieCentralizer ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
      (d').ambient)).map (Φ).toLieHom) ((1 : d.ambientˣ) : d.ambient) := by
    rw [h𝔪1]; exact hΦ𝔪 Y' hY'
  have hXr : IsRegularSS (lieCentralizer ((lieCentralizer (d').lie
      (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)).map (Φ).toLieHom)
      ((1 : d.ambientˣ) : d.ambient)) (Φ Y') :=
    (ι.isRegularSS_iff _ hX1).mp (by rw [hι]; exact hreg')
  have hGd' : ∀ g ∈ (d').G, ∀ Y ∈ (d').lie, (g : (d').ambient) * Y * (↑g⁻¹ : (d').ambient) ∈
      (d').lie := (d').conj_mem_lie_of_mem
  have := ι.jHat_eq_jHat_nilScale hG𝔪 ψ (pow_ne_zero _ two_ne_zero)
    (fun _ hg _ hY => conj_mem_lieCentralizer hGd' hg hY)
    (restrictForm_lieCentralizer_nondegenerate (d') h' hss)
    (isOpen_setOf_isRegularSS_lieCentralizer (d') h' hss)
    (fun O₂ μ ν => isOrbitMeasure_unique (d') ψ h' hss O₂ μ ν) O₁ (Φ Y') hX1 hXr
  rw [hι] at this
  rw [this, Equiv.trans_apply, Equiv.symm_apply_apply]

set_option maxHeartbeats 400000 in
-- the statement unifies several large centralizer types of the two ambient algebras
/-- **The `ĵ` chain at `g = fixEmbed(h') · diag u`**: with `𝔥 = 𝔤_g`, `𝔪 = Φ(𝔤'_{h'})`,
`𝔷 = 𝔥 ∩ 𝔪^⊥` and `c = 2^k`, `k = dim W − dim W'_x` (so `b(Φ X, Φ Y) = c b'(X, Y)`), there is a
bijection `E : Nil(G_g, 𝔪) ≃ Nil(G'_{h'}, 𝔤'_{h'})` with `Y ∈ E O'` whenever `Φ(Y) ∈ O'`, such
that for `Y' ∈ 𝔤'_{h'}` regular semisimple, `Z ∈ 𝔷` with `Z + Φ(Y')` regular semisimple in `𝔥`,
and orbits `O ⊆ 𝔥`, `O' ⊆ 𝔪` with the same elements:
* `ĵ_{𝔥, b}(O, Z + Φ(Y')) = ĵ_{𝔤'_{h'}, b'}(c E O', Y')`;
* `ĵ_{𝔥, b}(O, Z + Φ(Y')) = |c|_F^{δ/2} ĵ_{𝔤'_{h'}, b'}(E O', c Y')`, where
  `δ = dim 𝔤'_{h'} − dim (𝔤'_{h'})_{X₀}` for any `X₀ ∈ E O'` (BP (1.8.5), `jHat_smul_of_mem`).
Chain: `jHat_eq_of_central_fixAmb'`; `CentralizerIso.jHat_map` for `exists_centralizerIso_fixAmb`
(forms `b` and `c b'`); `jHat_scale` from `c b'` to `b'`. -/
theorem jHat_eq_jHat_fixAmb (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) (h' : ↥(d').G)
    {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x)
    (huΓ : d.IsGammaElt u)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) :
    ∃ E : NilOrbit (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
        ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
          (d').ambient)).map (Φ).toLieHom) ≃
      NilOrbit (grpCentralizer (d').G ((h' : ↥(d').G) : (d').ambientˣ))
        (lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)),
      (∀ O' (Y : (d').ambient), Y ∈ lieCentralizer (d').lie
          (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient) →
        Φ Y ∈ (Subtype.val '' nilOrbitSet O' : Set d.ambient) →
        Y ∈ (Subtype.val '' nilOrbitSet (E O') : Set _)) ∧
      ∀ (O : NilOrbit (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
          (lieCentralizer d.lie (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) :
            d.ambient))) O',
        (Subtype.val '' nilOrbitSet O : Set d.ambient) = Subtype.val '' nilOrbitSet O' →
        ∀ {Z Y' : _},
        Z ∈ (lieCentralizer d.lie
            (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)).toSubmodule ⊓
          d.bilin.orthogonal ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
            (d').ambient)).map (Φ).toLieHom).toSubmodule →
        Y' ∈ lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient) →
        IsRegularSS (lieCentralizer (d').lie
          (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) Y' →
        IsRegularSS (lieCentralizer d.lie
          (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)) (Z + Φ Y') →
        jHat _ _ d.bilin ψ O (Z + Φ Y') =
          jHat _ _ (d').bilin ψ (nilScale (algebraMap F (d').ambient ((2 : F) ^ (d.m - d.fixDim x)))
            (Algebra.commutes _) (fun Y hY => by
              rw [← Algebra.smul_def]; exact LieSubalgebra.smul_mem _ _ hY) (E O')) Y' ∧
        ∀ X₀ ∈ nilOrbitSet (E O'),
          jHat _ _ d.bilin ψ O (Z + Φ Y') =
            ((absFHalfPow ((2 : F) ^ (d.m - d.fixDim x))
              (Module.finrank F ↥(lieCentralizer (d').lie
                (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) -
               Module.finrank F ↥(lieCentralizer (lieCentralizer (d').lie
                (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) (X₀ : (d').ambient))) : ℝ) : ℂ) *
            jHat _ _ (d').bilin ψ (E O') (((2 : F) ^ (d.m - d.fixDim x)) • Y') := by
  set c : F := 2 ^ (d.m - d.fixDim x) with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ two_ne_zero
  have hG𝔪 := fun g hg Y hY => d.conj_mem_map_lieCentralizer_fixAmb hx hxss h' hfu hcent
    (g := g) (Y := Y) hg hY
  obtain ⟨ι, hι⟩ := d.exists_centralizerIso_fixAmb hx hxss h' hfu huΓ hcent
  have hG1 := grpCentralizer_one
    (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
  have h𝔪1 : lieCentralizer ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
      (d').ambient)).map (Φ).toLieHom) ((1 : d.ambientˣ) : d.ambient) =
      (lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom := by
    ext X; exact mem_lieCentralizer_units_one
  refine ⟨(nilOrbitCongr hG1 h𝔪1).symm.trans (ι.nilOrbitEquiv hG𝔪),
    fun O' Y hY hYO => d.mem_nilOrbitSet_centralizerIso_fixAmb hx ι hι hG𝔪 hG1 h𝔪1 O' Y hY hYO,
    fun O O' hOO' Z Y' hZ hY' hreg' hreg => ?_⟩
  have hchain := d.jHat_eq_jHat_nilScale_of_centralizerIso_fixAmb hx ψ hxss h' hu hfu huΓ hcent
    hss ι hι hG𝔪 hG1 h𝔪1 hOO' hZ hY' hreg' hreg
  refine ⟨hchain, fun X₀ hX₀ => ?_⟩
  have hGd' : ∀ g ∈ (d').G, ∀ Y ∈ (d').lie, (g : (d').ambient) * Y * (↑g⁻¹ : (d').ambient) ∈
      (d').lie := (d').conj_mem_lie_of_mem
  rw [hchain, jHat_smul_of_mem ψ hc0 (fun _ hg _ hY => conj_mem_lieCentralizer hGd' hg hY)
    (restrictForm_lieCentralizer_nondegenerate (d') h' hss)
    (isOpen_setOf_isRegularSS_lieCentralizer (d') h' hss)
    (fun O₂ μ ν => isOrbitMeasure_unique (d') ψ h' hss O₂ μ ν) _ hX₀ Y' hY' hreg', ← mul_assoc,
    Complex.ofReal_inv, mul_inv_cancel₀ (by exact_mod_cast absFHalfPow_ne_zero hc0 _), one_mul]

/-- `fixEmbed(diag' y') = diag(μ(y'))` for `y' ∈ GSpin(W'_x)`, `μ = GSpin.map (fixIsoW x)`
(`incl_map_fixIsoW`). -/
theorem fixEmbed_diag (y' : ↥(GSpin (d').QW)) :
    d.fixEmbed hx ((d').diag y') = d.diag (GSpin.map (d.fixIsoW x) (d').nondeg y') := by
  change d.pair (_, _) = d.pair (_, d.incl _)
  rw [incl_map_fixIsoW]
  rfl

/-- **Nilpotent elements of `𝔤_g` lie in `Φ(𝔤'_{h'})`** at `g = fixEmbed(diag' y') · diag u` with
`μ(y') u ∈ Γ(G,H)` (`exists_lift_of_isNilpotent`): the hypothesis `hnil` of
`exists_nilOrbitEquiv_of_le`. -/
theorem mem_map_of_isNilpotent_fixAmb (y' : ↥(GSpin (d').QW)) {u : ↥(GSpin d.QW)}
    (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x)
    (hyΓ : d.IsGammaElt (GSpin.map (d.fixIsoW x) (d').nondeg y' * u)) {N : d.ambient}
    (hN : N ∈ lieCentralizer d.lie
      (((d.fixEmbed hx ((d').diag y') * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient))
    (hn : IsNilpotent N) :
    N ∈ (lieCentralizer (d').lie ((((d').diag y' : ↥(d').G) : (d').ambientˣ) :
      (d').ambient)).map (Φ).toLieHom := by
  rw [d.fixEmbed_diag hx y', ← map_mul] at hN
  obtain ⟨Y', hY', -, hΦ⟩ := d.exists_lift_of_isNilpotent hx y' hu hfu hyΓ hN hn
  exact (LieSubalgebra.mem_map _ _ _).mpr ⟨Y', hY', hΦ⟩

/-- **`k = dim W − dim W'_x` is even** for semisimple `x` (`even_finrank_movedSub`:
`W = W'_x ⊕ W''_x`), so the scaling `c = 2^k` of `jHat_eq_jHat_fixAmb` is a square. -/
theorem even_m_sub_fixDim
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    Even (d.m - d.fixDim x) := by
  have hc := isCompl_fixedSub_movedSub x (fixedSub_inf_movedSub_of_isSS x hxss)
  have h := Submodule.finrank_add_eq_of_isCompl hc
  rw [Module.finrank_fin_fun] at h
  have he := even_finrank_movedSub d.nondeg x hxss
  change Even (d.m - Module.finrank F ↥(fixedSub x))
  have e : d.m - Module.finrank F ↥(fixedSub x) = Module.finrank F ↥(movedSub x) := by omega
  rw [e]
  exact he

end GGPData

end GSpinGGP
