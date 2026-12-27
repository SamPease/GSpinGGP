/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LeviGLPart
import GSpinGGP.TraceFormula.FixCentralizerProduct
import GSpinGGP.TraceFormula.JHatAlgHom
import GSpinGGP.TraceFormula.JHatScaleForm
import GSpinGGP.TraceFormula.JHatIdealSumFactor
import GSpinGGP.TraceFormula.JHatCentralRestrict
import GSpinGGP.Literature.GermUniqueLevi
import TauCeti.Algebra.BigOperators.Finprod

/-!
# The germ of a product function on a Levi subgroup

Let `M` be the Levi subgroup of `G` attached to a flag Levi datum `L`, `G̃` the group of the
weight-zero spaces, `ι : G̃(F) → M(F)` the embedding given by an algebra map `Φ` (`IsLeviMap`), and
`C` the `GL`-part of `M` (`glPart`), so that `M(F) = C · ι(G̃(F))` (Thesis §5.1.2, §9.3
(9.3.1)–(9.3.3)).

* `IsLeviMap.isIdealSum_levi`: `𝔩_{ι t} = glLieZero ⊕ Φ(𝔤̃_t)`, commuting ideals on which
  `M_{ι t} = C · ι(G̃_t)` acts independently;
* `IsLeviMap.nilOrbitProd`: `Nil(𝔠) × Nil(𝔤̃_t) ≃ Nil(𝔩_{ι t})`, `(N₁, N₂) ↦ N₁ + Φ N₂`;
* `IsLeviMap.hasGermExpansion_levi_prod`: if `θ(c · ι g) = θ_C(c) θ̃(g)` on regular elements, the
  products of the coefficients of `θ_C` at `1` and of `θ̃` at `t` expand `θ` at `ι t`;
* `IsLeviMap.germ_levi_prod`: `c_{θ, O₁ + ι O₂}(ι t) = c_{θ_C, O₁}(1) c_{θ̃, O₂}(t)`.

The character of an irreducible unitary `σ` of `M(F)` containing `σ̃` along `ι` is such a product:
`IsLeviMap.characterOn_levi_eq_mul` (`TraceFormula/LeviCharacterProduct.lean`).

Sources: Thesis §7.3 (the form `m_geom^L` on products `θ^{GL} ⊗ θ̃`); Beuzart-Plessis,
Astérisque 418, §11.3; Waldspurger, *Une formule intégrale reliée à la conjecture locale de
Gross-Prasad, 2e partie*, arXiv 0904.0314, §7.2 (4).
-/

noncomputable section

open Module CliffordAlgebra Topology MeasureTheory Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

/-! ## The scalars `F × F` in `C(W) × C(V)` -/

section Scalars

variable {F : Type*} [Field F] [Invertible (2 : F)] (d : GGPData F)

/-- The scalars `F × F` in `C(W) × C(V)`. -/
def scalarSub : Submodule F d.ambient :=
  LinearMap.range ((Algebra.linearMap F (CliffordAlgebra d.QW)).prodMap
    (Algebra.linearMap F (CliffordAlgebra d.QV)))

theorem mem_scalarSub {X : d.ambient} :
    X ∈ d.scalarSub ↔ ∃ r s : F, ((algebraMap F _ r, algebraMap F _ s) : d.ambient) = X :=
  ⟨fun ⟨p, hp⟩ => ⟨p.1, p.2, hp⟩, fun ⟨r, s, h⟩ => ⟨(r, s), h⟩⟩

theorem commute_of_mem_scalarSub {Z : d.ambient} (hZ : Z ∈ d.scalarSub)
    (X : d.ambient) : Commute Z X := by
  obtain ⟨r, s, rfl⟩ := d.mem_scalarSub.mp hZ
  exact d.commute_scalar r s X

end Scalars

end GGPData

namespace GGPData.FlagLeviDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}
  {L : d.FlagLeviDatum} {d' : GGPData F} {Φ : d'.ambient →ₐ[F] d.ambient}

namespace IsLeviMap

/-- **`Φ(𝔤̃_t)` is closed under Jordan parts** (`exists_jordan_map_lieCentralizer` in `d'`). -/
theorem exists_jordan_lieMap (hΦ : L.IsLeviMap Φ) (t : ↥d'.G) {a : d.ambient}
    (ha : a ∈ hΦ.lieMap t) :
    ∃ s ∈ hΦ.lieMap t, ∃ n ∈ hΦ.lieMap t,
      IsSS F s ∧ IsNilpotent n ∧ Commute s n ∧ a = s + n :=
  d'.exists_jordan_map_lieCentralizer _ Φ ha

/-- **`glLieZero` is closed under Jordan parts**: the parts of `X` commute with whatever `X`
commutes with (`exists_jordan_lie`), and the nilpotent part is orthogonal to the scalars
(`bilin_eq_zero_of_commute_of_isNilpotent`). -/
theorem _root_.GSpinGGP.GGPData.FlagLeviDatum.exists_jordan_glLieZero (L : d.FlagLeviDatum)
    {c : d.ambient} (hc : c ∈ L.glLieZero) :
    ∃ s ∈ L.glLieZero, ∃ n ∈ L.glLieZero,
      IsSS F s ∧ IsNilpotent n ∧ Commute s n ∧ c = s + n := by
  obtain ⟨hcC, -, -⟩ := L.mem_glLieZero.mp hc
  obtain ⟨hcl, hcw⟩ := L.mem_glLie.mp hcC
  obtain ⟨t, -, ht⟩ := L.exists_lie_eq_lieCentralizer
  rw [ht] at hcl
  obtain ⟨hcd, hct⟩ := mem_lieCentralizer.mp hcl
  obtain ⟨s, -, n, hn, hss, hnil, rfl, hsn⟩ := d.exists_jordan_lie hcd
  have hnmem : n ∈ L.glLieZero := by
    refine L.mem_glLieZero.mpr ⟨L.mem_glLie.mpr ⟨?_, fun a ha => ?_⟩, ?_, ?_⟩
    · rw [ht]
      exact mem_lieCentralizer.mpr
        ⟨hn, (hsn _ (show Commute (s + n) _ from hct.symm)).2.eq.symm⟩
    · exact (hsn _ (show Commute (s + n) a from (hcw a ha).symm)).2.eq.symm
    · exact bilin_eq_zero_of_commute_of_isNilpotent d (by simpa using d.commute_scalar 1 0 n) hnil
    · exact bilin_eq_zero_of_commute_of_isNilpotent d (by simpa using d.commute_scalar 0 1 n) hnil
  have hsmem : s ∈ L.glLieZero := by
    have := L.glLieZero.sub_mem hc hnmem
    rwa [add_sub_cancel_right] at this
  have hcsn : Commute s n := by
    have := (hsn _ (Commute.refl (s + n))).2.symm
    rw [show s = s + n - n by rw [add_sub_cancel_right]]
    exact this.sub_left (Commute.refl n)
  exact ⟨s, hsmem, n, hnmem, hss, hnil, hcsn, rfl⟩

/-- `C` preserves `glLieZero`: it preserves `𝔩`, commutes with the weight-zero vectors, and the
trace form is invariant. -/
theorem _root_.GSpinGGP.GGPData.FlagLeviDatum.conj_mem_glLieZero (L : d.FlagLeviDatum)
    {c : d.ambientˣ} (hc : c ∈ L.glPart) {X : d.ambient} (hX : X ∈ L.glLieZero) :
    (c : d.ambient) * X * ((c⁻¹ : d.ambientˣ) : d.ambient) ∈ L.glLieZero := by
  obtain ⟨hXC, h1, h2⟩ := L.mem_glLieZero.mp hX
  obtain ⟨hXl, hXw⟩ := L.mem_glLie.mp hXC
  obtain ⟨hcM, hcw⟩ := L.mem_glPart.mp hc
  have htr : ∀ z : d.ambient, Commute z (c : d.ambient) →
      d.bilin z ((c : d.ambient) * X * ((c⁻¹ : d.ambientˣ) : d.ambient)) = d.bilin z X :=
    fun z hz => by
    have e : (c : d.ambient) * z * ((c⁻¹ : d.ambientˣ) : d.ambient) = z := by
      rw [← hz.eq, mul_assoc, Units.mul_inv, mul_one]
    have := d.bilin_conj ⟨c, L.Mamb_le hcM⟩ z X
    exact (congrArg (fun w => d.bilin w _) e.symm).trans this
  refine L.mem_glLieZero.mpr ⟨L.mem_glLie.mpr ⟨L.conj_mem_lie hcM hXl, fun a ha => ?_⟩, ?_, ?_⟩
  · have h : Commute a (c : d.ambient) := hcw a ha
    exact ((h.mul_right (hXw a ha)).mul_right h.units_inv_right).eq
  · exact (htr _ (by simpa using d.commute_scalar 1 0 (c : d.ambient))).trans h1
  · exact (htr _ (by simpa using d.commute_scalar 0 1 (c : d.ambient))).trans h2

/-- **`𝔩_{ι t} = glLieZero ⊕ Φ(𝔤̃_t)`**, two commuting ideals on which `M_{ι t} = C · ι(G̃_t)` acts
independently, `C` on the first and `G̃_t` on the second (Thesis §9.3 (9.3.1)–(9.3.3)). -/
theorem isIdealSum_levi (hΦ : L.IsLeviMap Φ) (t : ↥d'.G) :
    IsIdealSum (grpCentralizer L.Mamb (hΦ.grpHom t : d.ambientˣ))
      (lieCentralizer L.lie ((hΦ.grpHom t : d.ambientˣ) : d.ambient))
      L.glLieZero (hΦ.lieMap t) := by
  have hcomm : ∀ a ∈ L.glLieZero, ∀ b, Commute a (Φ b) := fun a ha b =>
    hΦ.commute_of_mem_glLie (L.mem_glLieZero.mp ha).1 b
  have hcomm' : ∀ a ∈ L.glLieZero, ∀ c ∈ hΦ.lieMap t, Commute a c := fun a ha c hc => by
    obtain ⟨Y, -, rfl⟩ := (hΦ.mem_lieMap t).mp hc
    exact hcomm a ha Y
  have hdisj : Disjoint L.glLieZero.toSubmodule (hΦ.lieMap t).toSubmodule := by
    refine Submodule.disjoint_def.mpr fun X hX hX' => ?_
    obtain ⟨Y, hY, rfl⟩ := (hΦ.mem_lieMap t).mp hX'
    exact hΦ.eq_zero_of_map_mem_glLieZero (mem_lieCentralizer.mp hY).1 hX
  have hconj₁ : ∀ c ∈ L.glPart, ∀ h : ↥d'.G, ∀ Y ∈ L.glLieZero,
      ((c * (hΦ.grpHom h : d.ambientˣ) : d.ambientˣ) : d.ambient) * Y *
        (((c * (hΦ.grpHom h : d.ambientˣ))⁻¹ : d.ambientˣ) : d.ambient) =
      (c : d.ambient) * Y * ((c⁻¹ : d.ambientˣ) : d.ambient) := fun c _ h Y hY =>
    units_conj_mul_eq_left _ _ (hcomm Y hY _).symm
  have hconj₂ : ∀ c ∈ L.glPart, ∀ h : ↥d'.G, ∀ Y : d'.ambient,
      ((c * (hΦ.grpHom h : d.ambientˣ) : d.ambientˣ) : d.ambient) * Φ Y *
        (((c * (hΦ.grpHom h : d.ambientˣ))⁻¹ : d.ambientˣ) : d.ambient) =
      Φ (((h : d'.ambientˣ) : d'.ambient) * Y * (((h : d'.ambientˣ)⁻¹ : d'.ambientˣ) :
        d'.ambient)) := fun c hc h Y => by
    have e : Φ (((h : d'.ambientˣ) : d'.ambient) * Y * (((h : d'.ambientˣ)⁻¹ : d'.ambientˣ) :
        d'.ambient)) = ((hΦ.grpHom h : d.ambientˣ) : d.ambient) * Φ Y *
        (((hΦ.grpHom h : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) := by
      rw [map_mul, map_mul]; rfl
    rw [e]
    exact units_conj_mul_eq_right _ _ (e ▸ hΦ.commute_of_mem_glPart hc _)
  refine ⟨le_antisymm (fun X hX => ?_) (sup_le (fun X hX => ?_) (fun X hX => ?_)), hdisj, hcomm',
    fun a ha c hc hac => isNilpotent_of_isNilpotent_add_of_jordan hdisj hcomm'
      (fun _ h => L.exists_jordan_glLieZero h) (fun _ h => hΦ.exists_jordan_lieMap t h) ha hc hac,
    fun g hg Y hY => ?_, fun g hg Y hY => ?_, fun g₁ hg₁ g₂ hg₂ => ?_⟩
  · -- `𝔩_{ι t}` is contained in the sum
    obtain ⟨hXl, hXt⟩ := mem_lieCentralizer.mp hX
    obtain ⟨Y, hY, hXY⟩ := hΦ.exists_sub_mem_glLieZero hXl
    refine Submodule.mem_sup.mpr ⟨_, hXY, Φ Y, (hΦ.mem_lieMap t).mpr
      ⟨Y, mem_lieCentralizer.mpr ⟨hY, hΦ.injective ?_⟩, rfl⟩, sub_add_cancel _ _⟩
    have h1 : Commute ((hΦ.grpHom t : d.ambientˣ) : d.ambient) (X - (X - Φ Y)) :=
      (show Commute _ X from hXt).sub_right (hcomm _ hXY _).symm
    rw [sub_sub_cancel] at h1
    rw [map_mul, map_mul]
    exact h1.eq
  · exact mem_lieCentralizer.mpr ⟨L.glLie_le (L.mem_glLieZero.mp hX).1, (hcomm X hX _).symm.eq⟩
  · obtain ⟨Y, hY, rfl⟩ := (hΦ.mem_lieMap t).mp hX
    obtain ⟨hYl, hYt⟩ := mem_lieCentralizer.mp hY
    exact mem_lieCentralizer.mpr ⟨hΦ.map_mem_lie hYl, (show Commute _ _ from hYt).map Φ⟩
  · -- `M_{ι t}` preserves both summands
    obtain ⟨c, hc, h, -, rfl⟩ := hΦ.exists_mul_eq_of_mem_grpCentralizer t hg
    rw [hconj₁ c hc h Y hY]
    exact L.conj_mem_glLieZero hc hY
  · obtain ⟨c, hc, h, hh, rfl⟩ := hΦ.exists_mul_eq_of_mem_grpCentralizer t hg
    obtain ⟨Z, hZ, rfl⟩ := (hΦ.mem_lieMap t).mp hY
    rw [hconj₂ c hc h Z]
    exact (hΦ.mem_lieMap t).mpr
      ⟨_, conj_mem_lieCentralizer (fun k hk Y hY => d'.conj_mem_lie ⟨k, hk⟩ hY) hh hZ, rfl⟩
  · -- and acts on them independently
    obtain ⟨c₁, hc₁, h₁, -, rfl⟩ := hΦ.exists_mul_eq_of_mem_grpCentralizer t hg₁
    obtain ⟨c₂, hc₂, h₂, hh₂, rfl⟩ := hΦ.exists_mul_eq_of_mem_grpCentralizer t hg₂
    refine ⟨c₁ * (hΦ.grpHom h₂ : d.ambientˣ), Subgroup.mul_mem _
      (hΦ.glPart_le_grpCentralizer t hc₁) (hΦ.grpHom_mem_grpCentralizer t hh₂),
      fun Y hY => ?_, fun Y hY => ?_⟩
    · rw [hconj₁ c₁ hc₁ h₂ Y hY, hconj₁ c₁ hc₁ h₁ Y hY]
    · obtain ⟨Z, -, rfl⟩ := (hΦ.mem_lieMap t).mp hY
      rw [hconj₂ c₁ hc₁ h₂ Z, hconj₂ c₂ hc₂ h₂ Z]

/-- Semisimplicity splits along `glLieZero ⊕ Φ(𝔤̃_t)`. -/
theorem isSS_comp_levi (hΦ : L.IsLeviMap Φ) (t : ↥d'.G) :
    ∀ a ∈ L.glLieZero, ∀ c ∈ hΦ.lieMap t, IsSS F (a + c) → IsSS F a ∧ IsSS F c :=
  fun _ ha _ hc h => isSS_of_isSS_add_of_jordan (hΦ.isIdealSum_levi t).disj
    (hΦ.isIdealSum_levi t).comm (fun _ h => L.exists_jordan_glLieZero h)
    (fun _ h => hΦ.exists_jordan_lieMap t h) ha hc h

/-! ## The descent data `(M_y, 𝔩_y)` at a semisimple `y ∈ M(F)` -/

section Descent

variable (L : d.FlagLeviDatum) (y : ↥L.Mamb) (hy : IsSS F ((y : d.ambientˣ) : d.ambient))
include hy

/-- The regular semisimple set of `𝔩_y` is open. -/
theorem _root_.GSpinGGP.GGPData.FlagLeviDatum.isOpen_setOf_isRegularSS_lieCentralizer :
    IsOpen {Z : ↥(lieCentralizer L.lie ((y : d.ambientˣ) : d.ambient)) |
      IsRegularSS (lieCentralizer L.lie ((y : d.ambientˣ) : d.ambient)) (Z : d.ambient)} := by
  obtain ⟨z, hz, -, h⟩ := L.exists_grpCentralizer_eq_lieCentralizer_eq y hy
  rw [h]
  exact GSpinGGP.isOpen_setOf_isRegularSS_lieCentralizer d z hz

/-- Orbit measures and `ĵ` exist on `(M_y, 𝔩_y)` (`hc_exists_isOrbitMeasure_isJHat` at a semisimple
`z ∈ G(F)` with `(G_z, 𝔤_z) = (M_y, 𝔩_y)`). -/
theorem _root_.GSpinGGP.GGPData.FlagLeviDatum.exists_isOrbitMeasure_isJHat
    (ψ : NontrivialAddChar F) :
    ∀ O : NilOrbit (grpCentralizer L.Mamb y) (lieCentralizer L.lie ((y : d.ambientˣ) : d.ambient)),
      (∃ μ, IsOrbitMeasure _ _ d.bilin ψ O μ) ∧ ∃ j, IsJHat _ _ d.bilin ψ O j := by
  obtain ⟨z, hz, hG, h⟩ := L.exists_grpCentralizer_eq_lieCentralizer_eq y hy
  rw [hG, h]
  exact hc_exists_isOrbitMeasure_isJHat d ψ z hz

/-- Conjugates near `1` are chart points in `𝔩_y`. -/
theorem _root_.GSpinGGP.GGPData.FlagLeviDatum.eventually_conj_eq_orbitMap_lieCentralizer :
    ∀ X : ↥(lieCentralizer L.lie ((y : d.ambientˣ) : d.ambient)), ∀ C : Submodule F
      ↥(lieCentralizer L.lie ((y : d.ambientˣ) : d.ambient)),
      IsCompl C (LinearMap.ker (LieAlgebra.ad F
        ↥(lieCentralizer L.lie ((y : d.ambientˣ) : d.ambient)) X)) →
      ∀ U ∈ 𝓝 (0 : d.ambient), ∀ᶠ k : ↥(grpCentralizer L.Mamb y) in 𝓝 1, ∃ Y : ↥C,
        ((Y : ↥(lieCentralizer L.lie ((y : d.ambientˣ) : d.ambient))) : d.ambient) ∈ U ∧
        ((k : d.ambientˣ) : d.ambient) * (X : d.ambient) *
            (((k : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) =
          orbitMap F (X : d.ambient)
            ((Y : ↥(lieCentralizer L.lie ((y : d.ambientˣ) : d.ambient))) : d.ambient) := by
  obtain ⟨z, -, hG, h⟩ := L.exists_grpCentralizer_eq_lieCentralizer_eq y hy
  rw [hG, h]
  exact GGPData.eventually_conj_eq_orbitMap_lieCentralizer d z

end Descent

/-! ## The `GL`-part `(C, 𝔠)` as `(F × F) ⊕ glLieZero` -/

section GLPart

variable (L : d.FlagLeviDatum)

theorem _root_.GSpinGGP.GGPData.FlagLeviDatum.glLieZero_le : L.glLieZero ≤ L.glLie :=
  fun _ h => (L.mem_glLieZero.mp h).1

theorem _root_.GSpinGGP.GGPData.FlagLeviDatum.toSubmodule_glLie_eq :
    L.glLie.toSubmodule = d.scalarSub ⊔ L.glLieZero.toSubmodule := by
  refine le_antisymm (fun X hX => ?_) (sup_le (fun X hX => ?_) L.glLieZero_le)
  · exact Submodule.mem_sup.mpr ⟨_, d.mem_scalarSub.mpr ⟨_, _, rfl⟩, _,
      L.sub_scalar_mem_glLieZero hX, add_sub_cancel _ _⟩
  · obtain ⟨r, s, rfl⟩ := d.mem_scalarSub.mp hX
    exact L.scalar_mem_glLie r s

theorem _root_.GSpinGGP.GGPData.FlagLeviDatum.disjoint_scalarSub_glLieZero :
    Disjoint d.scalarSub L.glLieZero.toSubmodule := by
  refine Submodule.disjoint_def.mpr fun X hX hX' => ?_
  obtain ⟨r, s, rfl⟩ := d.mem_scalarSub.mp hX
  obtain ⟨-, h1, h2⟩ := L.mem_glLieZero_iff_scalarTrace.mp hX'
  rw [scalarTrace_algebraMap] at h1 h2
  rw [h1, h2, map_zero, map_zero]
  rfl

theorem _root_.GSpinGGP.GGPData.isSS_of_mem_scalarSub {Z : d.ambient} (hZ : Z ∈ d.scalarSub) :
    IsSS F Z := by
  obtain ⟨r, s, rfl⟩ := d.mem_scalarSub.mp hZ
  exact isSS_prod (isSS_algebraMap r) (isSS_algebraMap s)

theorem _root_.GSpinGGP.GGPData.FlagLeviDatum.bilin_scalarSub_glLieZero {Z W : d.ambient}
    (hZ : Z ∈ d.scalarSub) (hW : W ∈ L.glLieZero) : d.bilin Z W = 0 := by
  obtain ⟨r, s, rfl⟩ := d.mem_scalarSub.mp hZ
  obtain ⟨-, h1, h2⟩ := L.mem_glLieZero.mp hW
  have e : ((algebraMap F _ r, algebraMap F _ s) : d.ambient) = r • (1, 0) + s • (0, 1) := by
    refine Prod.ext ?_ ?_
    · change algebraMap F _ r = r • 1 + s • 0
      rw [smul_zero, add_zero, Algebra.algebraMap_eq_smul_one]
    · change algebraMap F _ s = r • 0 + s • 1
      rw [smul_zero, zero_add, Algebra.algebraMap_eq_smul_one]
  rw [e, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, h1, h2, smul_zero, smul_zero, add_zero]

/-- Nilpotent elements of `𝔠` lie in `glLieZero`. -/
theorem _root_.GSpinGGP.GGPData.FlagLeviDatum.mem_glLieZero_of_isNilpotent {N : d.ambient}
    (hN : N ∈ L.glLie) (hnil : IsNilpotent N) : N ∈ L.glLieZero :=
  L.mem_glLieZero.mpr ⟨hN,
    bilin_eq_zero_of_commute_of_isNilpotent d (by simpa using d.commute_scalar 1 0 N) hnil,
    bilin_eq_zero_of_commute_of_isNilpotent d (by simpa using d.commute_scalar 0 1 N) hnil⟩

/-- `C` preserves `𝔠`. -/
theorem _root_.GSpinGGP.GGPData.FlagLeviDatum.conj_mem_glLie {c : d.ambientˣ} (hc : c ∈ L.glPart)
    {X : d.ambient} (hX : X ∈ L.glLie) :
    (c : d.ambient) * X * ((c⁻¹ : d.ambientˣ) : d.ambient) ∈ L.glLie := by
  obtain ⟨hXl, hXw⟩ := L.mem_glLie.mp hX
  obtain ⟨hcM, hcw⟩ := L.mem_glPart.mp hc
  refine L.mem_glLie.mpr ⟨L.conj_mem_lie hcM hXl, fun a ha => ?_⟩
  have h : Commute a (c : d.ambient) := hcw a ha
  exact ((h.mul_right (hXw a ha)).mul_right h.units_inv_right).eq

theorem _root_.GSpinGGP.GGPData.FlagLeviDatum.exists_nilOrbitEquiv_glLieZero :
    ∃ E : NilOrbit L.glPart L.glLieZero ≃ NilOrbit L.glPart L.glLie, ∀ O,
      (Subtype.val '' nilOrbitSet (E O) : Set d.ambient) = Subtype.val '' nilOrbitSet O :=
  exists_nilOrbitEquiv_of_le L.glLieZero_le fun _ => L.mem_glLieZero_of_isNilpotent

/-- `Nil(𝔠) ≃ Nil(glLieZero)`, the same orbits. -/
def _root_.GSpinGGP.GGPData.FlagLeviDatum.nilOrbitGLZero :
    NilOrbit L.glPart L.glLieZero ≃ NilOrbit L.glPart L.glLie :=
  L.exists_nilOrbitEquiv_glLieZero.choose

theorem _root_.GSpinGGP.GGPData.FlagLeviDatum.image_nilOrbitSet_nilOrbitGLZero
    (O : NilOrbit L.glPart L.glLieZero) :
    (Subtype.val '' nilOrbitSet (L.nilOrbitGLZero O) : Set d.ambient) =
      Subtype.val '' nilOrbitSet O :=
  L.exists_nilOrbitEquiv_glLieZero.choose_spec O

/-- `e^X ∈ C` for `X ∈ 𝔠` near `0`. -/
theorem _root_.GSpinGGP.GGPData.FlagLeviDatum.eventually_expA_mem_glPart :
    ∀ᶠ X in 𝓝 (0 : d.ambient), X ∈ L.glLie → ∃ c ∈ L.glPart, (c : d.ambient) = expA F X := by
  filter_upwards [L.eventually_expA_mem_Mamb] with X hX hXC
  obtain ⟨hXl, hXw⟩ := L.mem_glLie.mp hXC
  obtain ⟨m, hm⟩ := hX hXl
  refine ⟨m, L.mem_glPart.mpr ⟨m.2, fun a ha => ?_⟩, hm⟩
  rw [hm]
  exact (commute_expA_of_commute (F := F) (show Commute a X from hXw a ha)).eq

/-- `e^X ∈ M(F)` with `X` near `0` forces `X ∈ 𝔩` (`M(F)` is a centralizer in `G(F)`:
`exists_grpCentralizer_eq_lieCentralizer_eq` at `1`). -/
theorem _root_.GSpinGGP.GGPData.FlagLeviDatum.eventually_mem_lie_of_expA_mem_Mamb :
    ∀ᶠ X in 𝓝 (0 : d.ambient), ∀ m ∈ L.Mamb, (m : d.ambient) = expA F X → X ∈ L.lie := by
  obtain ⟨U, hU, hcU⟩ := exists_nhds_commute_of_commute_expA F (A := d.ambient)
  obtain ⟨s, -, hGs, hs⟩ := L.exists_grpCentralizer_eq_lieCentralizer_eq 1 (isSS_one F)
  replace hGs : L.Mamb = grpCentralizer d.G s := (grpCentralizer_one _).symm.trans hGs
  replace hs : L.lie = lieCentralizer d.lie ((s : d.ambientˣ) : d.ambient) :=
    (lieCentralizer_one _).symm.trans hs
  filter_upwards [eventually_mem_lie_of_expA_mem d, hU] with X hX hXU m hm hmX
  rw [hs]
  refine mem_lieCentralizer.mpr ⟨hX ⟨m, L.Mamb_le hm⟩ hmX, (hcU X hXU _ ?_).eq⟩
  rw [hGs] at hm
  rw [← hmX]
  exact (congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp
    (Subgroup.mem_inf.mp hm).2)).symm

/-- `e^X ∈ C` with `X` near `0` forces `X ∈ 𝔠`. -/
theorem _root_.GSpinGGP.GGPData.FlagLeviDatum.eventually_mem_glLie_of_expA_mem :
    ∀ᶠ X in 𝓝 (0 : d.ambient), ∀ c ∈ L.glPart, (c : d.ambient) = expA F X → X ∈ L.glLie := by
  obtain ⟨U, hU, hcU⟩ := exists_nhds_commute_of_commute_expA F (A := d.ambient)
  filter_upwards [L.eventually_mem_lie_of_expA_mem_Mamb, hU] with X hX hXU c hc hcX
  obtain ⟨hcM, hcw⟩ := L.mem_glPart.mp hc
  refine L.mem_glLie.mpr ⟨hX c hcM hcX, fun a ha => (hcU X hXU a ?_).eq⟩
  rw [← hcX]; exact hcw a ha

/-- Orbit measures on `(C, 𝔠)` are unique. -/
theorem _root_.GSpinGGP.GGPData.FlagLeviDatum.isOrbitMeasure_unique_glLie (ψ : NontrivialAddChar F)
    (O : NilOrbit L.glPart L.glLie) (μ ν : Measure ↥L.glLie)
    (hμ : IsOrbitMeasure L.glPart L.glLie d.bilin ψ O μ)
    (hν : IsOrbitMeasure L.glPart L.glLie d.bilin ψ O ν) : μ = ν :=
  IsOrbitMeasure.eq_of_eventually_conj_eq_orbitMap (fun _ hg _ hY => L.conj_mem_glLie hg hY)
    (fun X _ C hC _ hU => eventually_conj_eq_orbitMap F L.eventually_expA_mem_glPart
      L.eventually_mem_glLie_of_expA_mem X C hC hU) hμ hν

end GLPart

/-! ## Nilpotent orbits and `ĵ` on the Levi subgroup -/

section Product

variable (hΦ : L.IsLeviMap Φ) (t : ↥d'.G)

/-- `glLieZero ⊥ Φ(𝔤̃_t)`, in the form of the hypothesis of the product formulas. -/
theorem forall_bilin_glLieZero_lieMap :
    ∀ a ∈ L.glLieZero, ∀ c ∈ hΦ.lieMap t, d.bilin a c = 0 ∧ d.bilin c a = 0 := by
  intro a ha c hc
  obtain ⟨Y, -, rfl⟩ := (hΦ.mem_lieMap t).mp hc
  exact ⟨hΦ.bilin_glLieZero_map ha Y, by
    rw [ggp_bilin_symm]; exact hΦ.bilin_glLieZero_map ha Y⟩

/-- `M_{ι t}` acts on `glLieZero` through `C`. -/
theorem exists_glPart_conj_eq (g : d.ambientˣ)
    (hg : g ∈ grpCentralizer L.Mamb (hΦ.grpHom t : d.ambientˣ)) :
    ∃ c ∈ L.glPart, ∀ Y ∈ L.glLieZero, (g : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) =
      (c : d.ambient) * Y * ((c⁻¹ : d.ambientˣ) : d.ambient) := by
  obtain ⟨c, hc, h, -, rfl⟩ := hΦ.exists_mul_eq_of_mem_grpCentralizer t hg
  exact ⟨c, hc, fun Y hY => units_conj_mul_eq_left _ _
    (hΦ.commute_of_mem_glLie (L.glLieZero_le hY) _).symm⟩

/-- `M_{ι t}` acts on `Φ(𝔤̃_t)` through `ι(G̃_t)`. -/
theorem exists_map_conj_eq (g : d.ambientˣ)
    (hg : g ∈ grpCentralizer L.Mamb (hΦ.grpHom t : d.ambientˣ)) :
    ∃ k ∈ (grpCentralizer d'.G (t : d'.ambientˣ)).map (Units.map Φ.toMonoidHom),
      ∀ Y ∈ hΦ.lieMap t, (g : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) =
        (k : d.ambient) * Y * ((k⁻¹ : d.ambientˣ) : d.ambient) := by
  obtain ⟨c, hc, h, hh, rfl⟩ := hΦ.exists_mul_eq_of_mem_grpCentralizer t hg
  refine ⟨_, Subgroup.mem_map_of_mem _ hh, fun Y hY => ?_⟩
  obtain ⟨Z, -, rfl⟩ := (hΦ.mem_lieMap t).mp hY
  have e : ((hΦ.grpHom h : d.ambientˣ) : d.ambient) * Φ Z *
      (((hΦ.grpHom h : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) =
      Φ (((h : d'.ambientˣ) : d'.ambient) * Z *
        (((h : d'.ambientˣ)⁻¹ : d'.ambientˣ) : d'.ambient)) := by
    rw [map_mul, map_mul]; rfl
  exact units_conj_mul_eq_right _ _ (e ▸ hΦ.commute_of_mem_glPart hc _)

theorem exists_grpCentralizer_conj_eq_of_mem_glPart (g : d.ambientˣ) (hg : g ∈ L.glPart) :
    ∃ k ∈ grpCentralizer L.Mamb (hΦ.grpHom t : d.ambientˣ), ∀ Y ∈ L.glLieZero,
      (g : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) =
        (k : d.ambient) * Y * ((k⁻¹ : d.ambientˣ) : d.ambient) :=
  ⟨g, hΦ.glPart_le_grpCentralizer t hg, fun _ _ => rfl⟩

theorem exists_grpCentralizer_conj_eq_of_mem_map (g : d.ambientˣ)
    (hg : g ∈ (grpCentralizer d'.G (t : d'.ambientˣ)).map (Units.map Φ.toMonoidHom)) :
    ∃ k ∈ grpCentralizer L.Mamb (hΦ.grpHom t : d.ambientˣ), ∀ Y ∈ hΦ.lieMap t,
      (g : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) =
        (k : d.ambient) * Y * ((k⁻¹ : d.ambientˣ) : d.ambient) := by
  obtain ⟨h, hh, rfl⟩ := hg
  exact ⟨_, hΦ.grpHom_mem_grpCentralizer t (h := ⟨h, (Subgroup.mem_inf.mp hh).1⟩) hh,
    fun _ _ => rfl⟩

/-- `Nil(glLieZero)` for `C` and for `M_{ι t}`. -/
def nilOrbitGLLevi : NilOrbit L.glPart L.glLieZero ≃
    NilOrbit (grpCentralizer L.Mamb (hΦ.grpHom t : d.ambientˣ)) L.glLieZero :=
  nilOrbitCongrOfConj (hΦ.exists_grpCentralizer_conj_eq_of_mem_glPart t)
    (hΦ.exists_glPart_conj_eq t)

/-- `Nil(𝔠) ≃ Nil(glLieZero)`, for `C = C_1` and `M_{ι t}`. -/
def nilOrbitGL : NilOrbit (grpCentralizer L.glPart (1 : d.ambientˣ))
      (lieCentralizer L.glLie ((1 : d.ambientˣ) : d.ambient)) ≃
    NilOrbit (grpCentralizer L.Mamb (hΦ.grpHom t : d.ambientˣ)) L.glLieZero :=
  ((nilOrbitCongr (grpCentralizer_one _) (lieCentralizer_one _)).trans
    L.nilOrbitGLZero.symm).trans (hΦ.nilOrbitGLLevi t)

/-- `Nil(𝔤̃_t) ≃ Nil(Φ(𝔤̃_t))`, for `G̃_t` and `M_{ι t}`. -/
def nilOrbitGS : NilOrbit (grpCentralizer d'.G (t : d'.ambientˣ))
      (lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient)) ≃
    NilOrbit (grpCentralizer L.Mamb (hΦ.grpHom t : d.ambientˣ)) (hΦ.lieMap t) :=
  (nilOrbitMapEquiv Φ hΦ.injective _ _).trans
    (nilOrbitCongrOfConj (hΦ.exists_grpCentralizer_conj_eq_of_mem_map t)
      (hΦ.exists_map_conj_eq t))

/-- **`Nil(𝔠) × Nil(𝔤̃_t) ≃ Nil(𝔩_{ι t})`**, `(N₁, N₂) ↦ N₁ + Φ N₂` (`nilOrbitProd_mk`): nilpotent
elements of `𝔠 = (F × F) ⊕ glLieZero` lie in `glLieZero`, `M_{ι t} = C · ι(G̃_t)` has the orbits of
`C` on `glLieZero` and those of `G̃_t` on `Φ(𝔤̃_t)`, and `IsIdealSum.nilOrbitEquiv` applies to
`isIdealSum_levi`. -/
def nilOrbitProd :
    (NilOrbit (grpCentralizer L.glPart (1 : d.ambientˣ))
        (lieCentralizer L.glLie ((1 : d.ambientˣ) : d.ambient)) ×
      NilOrbit (grpCentralizer d'.G (t : d'.ambientˣ))
        (lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient))) ≃
      NilOrbit (grpCentralizer L.Mamb (hΦ.grpHom t : d.ambientˣ))
        (lieCentralizer L.lie ((hΦ.grpHom t : d.ambientˣ) : d.ambient)) :=
  ((hΦ.nilOrbitGL t).prodCongr (hΦ.nilOrbitGS t)).trans (hΦ.isIdealSum_levi t).nilOrbitEquiv

theorem nilOrbitGL_mk (N : {X : d.ambient //
      X ∈ lieCentralizer L.glLie ((1 : d.ambientˣ) : d.ambient) ∧ IsNilpotent X})
    (hN : N.1 ∈ L.glLieZero) :
    hΦ.nilOrbitGL t (Quotient.mk _ N) = Quotient.mk _ ⟨N.1, hN, N.2.2⟩ := by
  change hΦ.nilOrbitGLLevi t (L.nilOrbitGLZero.symm (nilOrbitCongr _ _ (Quotient.mk _ N))) = _
  rw [nilOrbitCongr_mk]
  have e : L.nilOrbitGLZero.symm (Quotient.mk _ ⟨N.1, L.glLieZero_le hN, N.2.2⟩) =
      Quotient.mk _ ⟨N.1, hN, N.2.2⟩ := by
    refine (Equiv.symm_apply_eq _).mpr ?_
    obtain ⟨_, hq⟩ := (image_val_nilOrbitSet _).subset
      ((L.image_nilOrbitSet_nilOrbitGLZero (Quotient.mk _ ⟨N.1, hN, N.2.2⟩)).symm.subset
        ⟨⟨N.1, hN⟩, ⟨N.2.2, rfl⟩, rfl⟩)
    exact hq
  exact (congrArg (hΦ.nilOrbitGLLevi t) e).trans rfl

theorem nilOrbitProd_mk (N₁ : {X : d.ambient //
      X ∈ lieCentralizer L.glLie ((1 : d.ambientˣ) : d.ambient) ∧ IsNilpotent X})
    (N₂ : {X : d'.ambient // X ∈ lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient) ∧
      IsNilpotent X}) :
    ∃ h, hΦ.nilOrbitProd t (Quotient.mk _ N₁, Quotient.mk _ N₂) =
      Quotient.mk _ ⟨N₁.1 + Φ N₂.1, h⟩ := by
  have hN₁ : N₁.1 ∈ L.glLieZero :=
    L.mem_glLieZero_of_isNilpotent (mem_lieCentralizer.mp N₁.2.1).1 N₁.2.2
  have e₂ : hΦ.nilOrbitGS t (Quotient.mk _ N₂) = Quotient.mk _
      ⟨Φ N₂.1, (hΦ.mem_lieMap t).mpr ⟨N₂.1, N₂.2.1, rfl⟩, N₂.2.2.map Φ⟩ := by
    change nilOrbitCongrOfConj (hΦ.exists_grpCentralizer_conj_eq_of_mem_map t)
      (hΦ.exists_map_conj_eq t) (nilOrbitMapEquiv Φ hΦ.injective _ _ (Quotient.mk _ N₂)) = _
    rw [nilOrbitMapEquiv_mk]
    rfl
  have e : hΦ.nilOrbitProd t (Quotient.mk _ N₁, Quotient.mk _ N₂) =
      (hΦ.isIdealSum_levi t).nilOrbitEquiv (hΦ.nilOrbitGL t (Quotient.mk _ N₁),
        hΦ.nilOrbitGS t (Quotient.mk _ N₂)) := rfl
  rw [e, hΦ.nilOrbitGL_mk t N₁ hN₁, e₂, IsIdealSum.nilOrbitEquiv_mk]
  exact ⟨_, rfl⟩

/-- `O₁ + ι O₂` is regular iff `O₁` and `O₂` are. -/
theorem nilOrbitProd_mem_nilReg_iff (O₁ : NilOrbit (grpCentralizer L.glPart (1 : d.ambientˣ))
      (lieCentralizer L.glLie ((1 : d.ambientˣ) : d.ambient)))
    (O₂ : NilOrbit (grpCentralizer d'.G (t : d'.ambientˣ))
      (lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient))) :
    hΦ.nilOrbitProd t (O₁, O₂) ∈ NilReg _ _ ↔ O₁ ∈ NilReg _ _ ∧ O₂ ∈ NilReg _ _ := by
  have hS := hΦ.isIdealSum_levi t
  refine (hS.nilOrbitEquiv_mem_nilReg_iff _ _).trans (and_congr ?_ ?_)
  · refine (nilOrbitCongrOfConj_mem_nilReg_iff (hΦ.exists_grpCentralizer_conj_eq_of_mem_glPart t)
      (hΦ.exists_glPart_conj_eq t) (fun g hg Y hY => L.conj_mem_glLieZero hg hY) _).trans ?_
    rw [← nilOrbitEquiv_mem_nilReg_iff_in L.toSubmodule_glLie_eq L.disjoint_scalarSub_glLieZero
      (fun Z hZ a _ => d.commute_of_mem_scalarSub hZ a)
      (fun g hg Y hY => L.conj_mem_glLieZero hg hY) (fun g hg Y hY => L.conj_mem_glLie hg hY)
      L.nilOrbitGLZero
      L.image_nilOrbitSet_nilOrbitGLZero]
    change L.nilOrbitGLZero (L.nilOrbitGLZero.symm _) ∈ _ ↔ _
    rw [Equiv.apply_symm_apply]
    exact nilOrbitCongr_mem_nilReg_iff _ _ _
  · have hH := fun g hg Y hY => conj_mem_lieCentralizer (z := (t : d'.ambientˣ)) (g := g) (X := Y)
      d'.conj_mem_lie_of_mem hg hY
    exact (nilOrbitCongrOfConj_mem_nilReg_iff (hΦ.exists_grpCentralizer_conj_eq_of_mem_map t)
      (hΦ.exists_map_conj_eq t) (conj_mem_map_algHom Φ _ _ hH) _).trans
        (nilOrbitMapEquiv_mem_nilReg_iff _ _ _ _ hH _)

/-- **The trace form is nondegenerate on `𝔠`**: it is on `glLieZero` (a summand of `𝔩`) and on the
scalars. -/
theorem restrictForm_glLie_nondegenerate (hnd₀ : (restrictForm L.glLieZero d.bilin).Nondegenerate) :
    (restrictForm L.glLie d.bilin).Nondegenerate := by
  have key : ∀ Z ∈ L.glLie, (∀ W ∈ L.glLie, d.bilin Z W = 0) → Z = 0 := by
    intro Z hZ h
    have h10 := h _ (L.scalar_mem_glLie 1 0)
    have h01 := h _ (L.scalar_mem_glLie 0 1)
    rw [map_one, map_zero, ggp_bilin_symm] at h10 h01
    have hZ₀ : Z ∈ L.glLieZero := L.mem_glLieZero.mpr ⟨hZ, h10, h01⟩
    exact congrArg Subtype.val (hnd₀.1 ⟨Z, hZ₀⟩ fun W => h W (L.glLieZero_le W.2))
  refine ⟨fun Z h => Subtype.ext (key Z Z.2 fun W hW => h ⟨W, hW⟩), fun Z h =>
    Subtype.ext (key Z Z.2 fun W hW => ?_)⟩
  rw [ggp_bilin_symm]
  exact h ⟨W, hW⟩

/-- Regularity in `𝔠` of an element of `glLieZero`, seen in `𝔩_{ι t}` next to a regular element of
`Φ(𝔤̃_t)`. -/
theorem isRegularSS_glLie_add_iff {s Z : d.ambient} (hs : s ∈ d.scalarSub) (hZ : Z ∈ L.glLieZero)
    {Y : d.ambient} (hY : Y ∈ hΦ.lieMap t) (hYr : IsRegularSS (hΦ.lieMap t) Y) :
    IsRegularSS L.glLie (s + Z) ↔
      IsRegularSS (lieCentralizer L.lie ((hΦ.grpHom t : d.ambientˣ) : d.ambient)) (Z + Y) := by
  have hS := hΦ.isIdealSum_levi t
  have hss := hΦ.isSS_comp_levi t
  have h1 := hS.isRegularSS_sumEquiv_iff hss (⟨Z, hZ⟩, ⟨Y, hY⟩)
  rw [hS.coe_sumEquiv_apply] at h1
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ h1.symm
  · exact ⟨isRegularSS_of_central_add_in L.glLieZero_le
      (fun a _ => d.commute_of_mem_scalarSub hs a) (d.commute_of_mem_scalarSub hs Z)
      (d.isSS_of_mem_scalarSub (neg_mem hs)) h, hYr⟩
  · exact isRegularSS_central_add_of_isRegularSS_in L.toSubmodule_glLie_eq
      (fun Z hZ a _ => d.commute_of_mem_scalarSub hZ a) hs (d.isSS_of_mem_scalarSub hs) hZ h.1

/-- **The regular semisimple set of `𝔠` is open**: translate by a regular element of `Φ(𝔤̃_t)` into
`𝔩_{ι t}`. -/
theorem isOpen_setOf_isRegularSS_glLie (ht : IsSS F ((t : d'.ambientˣ) : d'.ambient))
    {Y : d.ambient} (hY : Y ∈ hΦ.lieMap t) (hYr : IsRegularSS (hΦ.lieMap t) Y) :
    IsOpen {Z : ↥L.glLie | IsRegularSS L.glLie (Z : d.ambient)} := by
  have hopen := L.isOpen_setOf_isRegularSS_lieCentralizer (hΦ.grpHom t) (isSS_algHom Φ ht)
  -- the projection `𝔠 → glLieZero`
  let σW : d.ambient →ₗ[F] F := (scalarTrace d.QW).comp (LinearMap.fst F _ _)
  let σV : d.ambient →ₗ[F] F := (scalarTrace d.QV).comp (LinearMap.snd F _ _)
  let p : d.ambient →ₗ[F] d.ambient :=
    ((Algebra.linearMap F _).comp σW).prod ((Algebra.linearMap F _).comp σV)
  have hp : ∀ X : d.ambient, p X =
      (algebraMap F _ (scalarTrace d.QW X.1), algebraMap F _ (scalarTrace d.QV X.2)) := fun _ => rfl
  have := isTopologicalRing_of_moduleTopology F d.ambient
  have hpc : Continuous p := IsModuleTopology.continuous_of_linearMap p
  have hS := hΦ.isIdealSum_levi t
  have hmem : ∀ Z : ↥L.glLie, (Z : d.ambient) - p Z ∈ L.glLieZero := fun Z =>
    L.sub_scalar_mem_glLieZero Z.2
  let f : ↥L.glLie → ↥(lieCentralizer L.lie ((hΦ.grpHom t : d.ambientˣ) : d.ambient)) := fun Z =>
    ⟨(Z : d.ambient) - p Z + Y, LieSubalgebra.add_mem _ (hS.le₁ (hmem Z)) (hS.le₂ hY)⟩
  have hf : Continuous f := ((continuous_subtypeVal.sub (hpc.comp continuous_subtypeVal)).add
    continuous_const).subtype_mk _
  convert hopen.preimage hf using 1
  ext Z
  have := hΦ.isRegularSS_glLie_add_iff t (d.mem_scalarSub.mpr ⟨_, _, (hp Z).symm⟩) (hmem Z) hY hYr
  rwa [add_sub_cancel] at this

include hΦ in
/-- **`ĵ` on `𝔠` in terms of `glLieZero`**: `ĵ_𝔠(O₁, s + Z) = ĵ_{glLieZero}(O₁, Z)` for `s`
scalar, `Z ∈ glLieZero` and `s + Z` regular. -/
theorem jHat_glLie_eq_glLieZero (ψ : NontrivialAddChar F)
    (ht : IsSS F ((t : d'.ambientˣ) : d'.ambient))
    (O₁ : NilOrbit (grpCentralizer L.glPart (1 : d.ambientˣ))
      (lieCentralizer L.glLie ((1 : d.ambientˣ) : d.ambient)))
    {s Z : d.ambient} (hs : s ∈ d.scalarSub) (hZ : Z ∈ L.glLieZero)
    {Y : d'.ambient} (hY : Y ∈ lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient))
    (hYr : IsRegularSS (lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient)) Y)
    (hreg : IsRegularSS L.glLie (s + Z)) :
    jHat (grpCentralizer L.glPart (1 : d.ambientˣ))
        (lieCentralizer L.glLie ((1 : d.ambientˣ) : d.ambient)) d.bilin ψ O₁ (s + Z) =
      jHat L.glPart L.glLieZero d.bilin ψ (L.nilOrbitGLZero.symm
        (nilOrbitCongr (grpCentralizer_one _) (lieCentralizer_one _) O₁)) Z := by
  have hS := hΦ.isIdealSum_levi t
  have hyss : IsSS F ((hΦ.grpHom t : d.ambientˣ) : d.ambient) := isSS_algHom Φ ht
  have hΦY : Φ Y ∈ hΦ.lieMap t := (hΦ.mem_lieMap t).mpr ⟨Y, hY, rfl⟩
  have hΦYr : IsRegularSS (hΦ.lieMap t) (Φ Y) :=
    (isRegularSS_map_iff Φ hΦ.injective _ Y).mpr hYr
  have hss := hΦ.isSS_comp_levi t
  have horth := hΦ.forall_bilin_glLieZero_lieMap t
  have hnd := L.restrictForm_lieCentralizer_nondegenerate (hΦ.grpHom t) hyss
  have hnd₀ := hS.restrictForm_nondegenerate_left horth hnd
  have hopen := L.isOpen_setOf_isRegularSS_lieCentralizer (hΦ.grpHom t) hyss
  have hsurj := L.eventually_conj_eq_orbitMap_lieCentralizer (hΦ.grpHom t) hyss
  have hJ := L.exists_isOrbitMeasure_isJHat (hΦ.grpHom t) hyss ψ
  have hr : IsRegularSS (lieCentralizer L.lie ((hΦ.grpHom t : d.ambientˣ) : d.ambient))
      (Z + Φ Y) :=
    (hΦ.isRegularSS_glLie_add_iff t hs hZ hΦY hΦYr).mp hreg
  have hr' : IsRegularSS (lieCentralizer L.lie ((hΦ.grpHom t : d.ambientˣ) : d.ambient))
      (hS.sumEquiv (⟨Z, hZ⟩, ⟨Φ Y, hΦY⟩) : d.ambient) := by
    rw [hS.coe_sumEquiv_apply]; exact hr
  set O' := L.nilOrbitGLZero.symm (nilOrbitCongr (grpCentralizer_one _) (lieCentralizer_one _) O₁)
    with hO'
  have hμ : ∃ μ, IsOrbitMeasure L.glPart L.glLieZero d.bilin ψ O' μ := by
    have := hS.exists_isOrbitMeasure_left (O₁ := hΦ.nilOrbitGLLevi t O') (hJ _).1
    rwa [nilOrbitGLLevi, isOrbitMeasure_nilOrbitCongrOfConj] at this
  have hj : ∃ j, IsJHat L.glPart L.glLieZero d.bilin ψ O' j := by
    have := hS.exists_isJHat_left horth d.bilin_lie_invariant hnd hsurj hopen
      (V₂ := {W | IsRegularSS _ (hS.sumEquiv (⟨Z, hZ⟩, W) : d.ambient)})
      (hopen.preimage (hS.sumHomeomorph.continuous.comp (Continuous.prodMk_right _)))
      ⟨⟨Φ Y, hΦY⟩, hr'⟩ (fun W hW => ((hS.isRegularSS_sumEquiv_iff hss _).mp hW).2)
      (O₁ := hΦ.nilOrbitGLLevi t O') (hJ _).1 (hJ _).2
    rwa [nilOrbitGLLevi, isJHat_nilOrbitCongrOfConj] at this
  have hOO : (Subtype.val '' nilOrbitSet (nilOrbitCongr (grpCentralizer_one L.glPart)
      (lieCentralizer_one L.glLie) O₁) : Set d.ambient) = Subtype.val '' nilOrbitSet O' := by
    rw [← L.image_nilOrbitSet_nilOrbitGLZero, hO', Equiv.apply_symm_apply]
  have hopenC := hΦ.isOpen_setOf_isRegularSS_glLie t ht hΦY hΦYr
  exact (jHat_nilOrbitCongr (grpCentralizer_one L.glPart) (lieCentralizer_one L.glLie)
    d.bilin ψ O₁ (s + Z)).symm.trans <|
    jHat_eq_of_central_in ψ L.toSubmodule_glLie_eq L.disjoint_scalarSub_glLieZero
      (fun W hW a _ => d.commute_of_mem_scalarSub hW a) (fun W hW => d.isSS_of_mem_scalarSub hW)
      (fun W hW V hV => L.bilin_scalarSub_glLieZero hW hV) (restrictForm_glLie_nondegenerate hnd₀)
      hnd₀ (fun g hg W hW => L.conj_mem_glLieZero hg hW) (L.isOrbitMeasure_unique_glLie ψ)
      hopenC hOO hμ hj hs hZ hreg

/-- **The product formula for `ĵ` on the Levi subgroup**:
`ĵ_{𝔩_{ι t}}(O₁ + ι O₂, Z + Φ Y) = ĵ_𝔠(O₁, Z) ĵ_{𝔤̃_t}(O₂, Y)` for `Z ∈ glLieZero`, `Y ∈ 𝔤̃_t` with
`Z + Φ Y` regular.  `IsIdealSum.jHat_sumEquiv_of_forall` for `isIdealSum_levi`; on `Φ(𝔤̃_t)`,
`jHat_nilOrbitMapEquiv` and `jHat_scaleForm_sq` (the trace form pulls back to a rescaling by
squares, `exists_bilin_map`); on `glLieZero`, `jHat_glLie_eq_glLieZero`. -/
theorem jHat_nilOrbitProd (ψ : NontrivialAddChar F) (ht : IsSS F ((t : d'.ambientˣ) : d'.ambient))
    (O₁ : NilOrbit (grpCentralizer L.glPart (1 : d.ambientˣ))
      (lieCentralizer L.glLie ((1 : d.ambientˣ) : d.ambient)))
    (O₂ : NilOrbit (grpCentralizer d'.G (t : d'.ambientˣ))
      (lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient)))
    {Z : d.ambient} (hZ : Z ∈ L.glLieZero) {Y : d'.ambient}
    (hY : Y ∈ lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient))
    (hr : IsRegularSS (lieCentralizer L.lie ((hΦ.grpHom t : d.ambientˣ) : d.ambient)) (Z + Φ Y)) :
    jHat (grpCentralizer L.Mamb (hΦ.grpHom t : d.ambientˣ))
        (lieCentralizer L.lie ((hΦ.grpHom t : d.ambientˣ) : d.ambient)) d.bilin ψ
        (hΦ.nilOrbitProd t (O₁, O₂)) (Z + Φ Y) =
      jHat (grpCentralizer L.glPart (1 : d.ambientˣ))
          (lieCentralizer L.glLie ((1 : d.ambientˣ) : d.ambient)) d.bilin ψ O₁ Z *
        jHat (grpCentralizer d'.G (t : d'.ambientˣ))
          (lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient)) d'.bilin ψ O₂ Y := by
  have hS := hΦ.isIdealSum_levi t
  have hyss : IsSS F ((hΦ.grpHom t : d.ambientˣ) : d.ambient) := isSS_algHom Φ ht
  have hΦY : Φ Y ∈ hΦ.lieMap t := (hΦ.mem_lieMap t).mpr ⟨Y, hY, rfl⟩
  have hss := hΦ.isSS_comp_levi t
  have horth := hΦ.forall_bilin_glLieZero_lieMap t
  have hnd := L.restrictForm_lieCentralizer_nondegenerate (hΦ.grpHom t) hyss
  have hopen := L.isOpen_setOf_isRegularSS_lieCentralizer (hΦ.grpHom t) hyss
  have hsurj := L.eventually_conj_eq_orbitMap_lieCentralizer (hΦ.grpHom t) hyss
  have hJ := L.exists_isOrbitMeasure_isJHat (hΦ.grpHom t) hyss ψ
  have hr' : IsRegularSS (lieCentralizer L.lie ((hΦ.grpHom t : d.ambientˣ) : d.ambient))
      (hS.sumEquiv (⟨Z, hZ⟩, ⟨Φ Y, hΦY⟩) : d.ambient) := by rw [hS.coe_sumEquiv_apply]; exact hr
  obtain ⟨hZr, hΦYr⟩ := (hS.isRegularSS_sumEquiv_iff hss _).mp hr'
  have hYr : IsRegularSS (lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient)) Y :=
    (isRegularSS_map_iff Φ hΦ.injective _ Y).mp hΦYr
  refine (hS.jHat_sumEquiv_of_forall horth d.bilin_lie_invariant hnd hsurj hss hopen hJ
    (O₁ := hΦ.nilOrbitGL t O₁) (O₂ := hΦ.nilOrbitGS t O₂) (⟨Z, hZ⟩, ⟨Φ Y, hΦY⟩) hr').trans
    (congrArg₂ (· * ·) ?_ ?_)
  · -- the `GL`-part
    have e1 : jHat (grpCentralizer L.Mamb (hΦ.grpHom t : d.ambientˣ)) L.glLieZero d.bilin ψ
        (hΦ.nilOrbitGL t O₁) Z = jHat L.glPart L.glLieZero d.bilin ψ _ Z :=
      jHat_nilOrbitCongrOfConj (hΦ.exists_grpCentralizer_conj_eq_of_mem_glPart t)
        (hΦ.exists_glPart_conj_eq t) _ _ _ _
    have e2 := hΦ.jHat_glLie_eq_glLieZero t ψ ht O₁ (zero_mem _) hZ hY hYr
      ((hΦ.isRegularSS_glLie_add_iff t (zero_mem _) hZ hΦY hΦYr).mpr hr)
    rw [zero_add] at e2
    exact e1.trans e2.symm
  · -- the factor `Φ(𝔤̃_t)`
    obtain ⟨α, β, hα, hβ, hαβ⟩ := hΦ.exists_bilin_map
    refine (jHat_nilOrbitCongrOfConj (hΦ.exists_grpCentralizer_conj_eq_of_mem_map t)
      (hΦ.exists_map_conj_eq t) d.bilin ψ _ _).trans ?_
    refine (jHat_nilOrbitMapEquiv Φ hΦ.injective _ _
      (fun _ hg _ hY => conj_mem_lieCentralizer d'.conj_mem_lie_of_mem hg hY)
      (b := scaleForm d'.bilin (algebraMap F _ (α ^ 2), algebraMap F _ (β ^ 2))) hαβ ψ
      (hS.restrictForm_nondegenerate_right horth hnd)
      (GSpinGGP.isOpen_setOf_isRegularSS_lieCentralizer d' t ht)
      (fun O μ ν hμ hν => d'.isOrbitMeasure_unique_scaleForm ψ t ht (pow_ne_zero 2 hα)
        (pow_ne_zero 2 hβ) O μ ν hμ hν) O₂ hY hYr).trans ?_
    exact d'.jHat_scaleForm_sq ψ t ht hα hβ O₂ hY hYr


end Product

/-! ## The germ expansion on the Levi subgroup -/

/-- **Small elements of `𝔩_{ι t}` have small components** `Z ∈ glLieZero`, `Y ∈ 𝔤̃_t`. -/
theorem exists_nhds_forall_exists_add_eq (hΦ : L.IsLeviMap Φ) (t : ↥d'.G) {V₁ : Set d.ambient}
    (hV₁ : V₁ ∈ 𝓝 (0 : d.ambient)) {V₂ : Set d'.ambient} (hV₂ : V₂ ∈ 𝓝 (0 : d'.ambient)) :
    ∃ ω ∈ 𝓝 (0 : d.ambient), ∀ X ∈ ω,
      X ∈ lieCentralizer L.lie ((hΦ.grpHom t : d.ambientˣ) : d.ambient) →
      ∃ Z ∈ L.glLieZero, Z ∈ V₁ ∧ ∃ Y ∈ lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient),
        Y ∈ V₂ ∧ Z + Φ Y = X := by
  have hS := hΦ.isIdealSum_levi t
  obtain ⟨r, hr⟩ := Φ.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hΦ.injective)
  have hrΦ : ∀ Y, r (Φ Y) = Y := fun Y => LinearMap.congr_fun hr Y
  have := isTopologicalRing_of_moduleTopology F d'.ambient
  have hrc : Continuous r := IsModuleTopology.continuous_of_linearMap r
  have hV₂' : r ⁻¹' V₂ ∈ 𝓝 (0 : d.ambient) :=
    hrc.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hV₂)
  have h0 : hS.sumHomeomorph.symm 0 = 0 := by
    rw [Homeomorph.symm_apply_eq]
    exact (map_zero hS.sumEquiv).symm
  have hcont : Tendsto hS.sumHomeomorph.symm (𝓝 0) (𝓝 (0, 0)) :=
    hS.sumHomeomorph.symm.continuous.tendsto' 0 (0, 0) h0
  have hev : ∀ᶠ x in 𝓝 0, ((hS.sumHomeomorph.symm x).1 : d.ambient) ∈ V₁ ∧
      r ((hS.sumHomeomorph.symm x).2 : d.ambient) ∈ V₂ :=
    hcont.eventually (prod_mem_nhds (continuous_subtypeVal.continuousAt.preimage_mem_nhds hV₁)
      (continuous_subtypeVal.continuousAt.preimage_mem_nhds hV₂'))
  obtain ⟨ω, hω, hωsub⟩ := (mem_nhds_subtype _ _ _).mp hev
  refine ⟨ω, hω, fun X hXω hX => ?_⟩
  obtain ⟨p, hp⟩ := hS.sumHomeomorph.surjective ⟨X, hX⟩
  have hpX : (p.1 : d.ambient) + p.2 = X := by
    rw [← hS.coe_sumEquiv_apply]
    exact congrArg Subtype.val hp
  have h : (⟨X, hX⟩ : ↥(lieCentralizer L.lie _)) ∈ _ := hωsub hXω
  rw [← hp, Set.mem_ofPred_eq, Homeomorph.symm_apply_apply] at h
  obtain ⟨Y, hY, hYp⟩ := (hΦ.mem_lieMap t).mp p.2.2
  refine ⟨p.1, p.1.2, h.1, Y, hY, ?_, by rw [hYp, hpX]⟩
  have h₂ := h.2
  rwa [← hYp, hrΦ] at h₂

/-- **Regularity of the components** of a regular element of `𝔩_{ι t}`. -/
theorem isRegularSS_of_isRegularSS_add (hΦ : L.IsLeviMap Φ) (t : ↥d'.G) {Z : d.ambient}
    (hZ : Z ∈ L.glLieZero) {Y : d'.ambient}
    (hY : Y ∈ lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient))
    (hr : IsRegularSS (lieCentralizer L.lie ((hΦ.grpHom t : d.ambientˣ) : d.ambient)) (Z + Φ Y)) :
    IsRegularSS L.glLie Z ∧
      IsRegularSS (lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient)) Y := by
  have hS := hΦ.isIdealSum_levi t
  have hΦY : Φ Y ∈ hΦ.lieMap t := (hΦ.mem_lieMap t).mpr ⟨Y, hY, rfl⟩
  obtain ⟨-, hΦYr⟩ := (hS.isRegularSS_sumEquiv_iff (hΦ.isSS_comp_levi t) (⟨Z, hZ⟩, ⟨Φ Y, hΦY⟩)).mp
    (by rw [hS.coe_sumEquiv_apply]; exact hr)
  refine ⟨?_, (isRegularSS_map_iff Φ hΦ.injective _ Y).mp hΦYr⟩
  have := (hΦ.isRegularSS_glLie_add_iff t (zero_mem _) hZ hΦY hΦYr).mpr hr
  rwa [zero_add] at this

/-- **The product of two germ expansions is a germ expansion on the Levi subgroup** (Thesis §7.3;
Waldspurger, arXiv 0904.0314, §7.2 (4)): if `θ(c · ι g) = θ_C(c) θ̃(g)` on regular
elements, `θ_C` has the expansion `c_C` at `1` and `θ̃` the expansion `c'` at `t`, then
`O₁ + ι O₂ ↦ c_C(O₁) c'(O₂)` expands `θ` at `ι t`.

Proof: for `X = Z + Φ Y` small in `𝔩_{ι t} = glLieZero + Φ(𝔤̃_t)`, `ι(t) e^X = e^Z · ι(t e^Y)`, and
`ĵ(O₁ + ι O₂, X) = ĵ(O₁, Z) ĵ(O₂, Y)` (`jHat_nilOrbitProd`). -/
theorem hasGermExpansion_levi_prod (hΦ : L.IsLeviMap Φ) (ψ : NontrivialAddChar F) (t : ↥d'.G)
    (ht : IsSS F ((t : d'.ambientˣ) : d'.ambient))
    {θ : ↥L.Mamb → ℂ} {θC : ↥L.glPart → ℂ} {θ' : ↥d'.G → ℂ}
    (hθ : ∀ c ∈ regularSet L.glPart L.glLie, ∀ g ∈ regularSet d'.G d'.lie,
      θ (Subgroup.inclusion L.glPart_le c * hΦ.grpHom g) = θC c * θ' g)
    {cC : NilOrbit (grpCentralizer L.glPart (1 : ↥L.glPart))
      (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)) → ℂ}
    (hC : HasGermExpansion L.glPart L.glLie d.bilin ψ θC 1 cC)
    {c' : NilOrbit (grpCentralizer d'.G t)
      (lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient)) → ℂ}
    (h' : HasGermExpansion d'.G d'.lie d'.bilin ψ θ' t c') :
    HasGermExpansion L.Mamb L.lie d.bilin ψ θ (hΦ.grpHom t) fun O =>
      cC ((hΦ.nilOrbitProd t).symm O).1 * c' ((hΦ.nilOrbitProd t).symm O).2 := by
  obtain ⟨hcfin, ωC, hωC, hCexp⟩ := hC
  obtain ⟨hc'fin, ω', hω', h'exp⟩ := h'
  refine ⟨((hcfin.prod hc'fin).preimage (hΦ.nilOrbitProd t).symm.injective.injOn).subset
    fun O hO => ⟨left_ne_zero_of_mul hO, right_ne_zero_of_mul hO⟩, ?_⟩
  -- the neighbourhoods on which `exp` is additive on commuting elements and preserves regularity
  obtain ⟨Ua, hUa, hadd⟩ := expA_add_of_commute F (A := d.ambient)
  obtain ⟨Ur, hUr, hregC⟩ := exists_nhds_isRegularSS_expA F L.glLie
  obtain ⟨Ut, hUt, hregt⟩ := exists_nhds_mul_expA_mem_regularSet d' t ht
  have hUa' : Φ ⁻¹' Ua ∈ 𝓝 (0 : d'.ambient) := by
    have := isTopologicalRing_of_moduleTopology F d.ambient
    have hΦc : Continuous Φ := IsModuleTopology.continuous_of_linearMap Φ.toLinearMap
    exact hΦc.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hUa)
  -- `X = Z + Φ Y` with `Z ∈ glLieZero`, `Y ∈ 𝔤̃_t` small, `c = e^Z ∈ C` and `g = e^Y ∈ G̃(F)`
  obtain ⟨ω, hω, hωX⟩ := hΦ.exists_nhds_forall_exists_add_eq t
    (inter_mem (inter_mem (inter_mem hωC hUa) hUr) L.eventually_expA_mem_glPart)
    (inter_mem (inter_mem (inter_mem hω' hUt) hUa') (eventually_expA_mem_G d'))
  refine ⟨ω, hω, fun X hXω hX hXr y hy => ?_⟩
  obtain ⟨Z, hZ, ⟨⟨⟨hZω, hZa⟩, hZr⟩, hZexp⟩, Y, hYt', ⟨⟨⟨hYω, hYt⟩, hYa⟩, hYexp⟩, rfl⟩ :=
    hωX X hXω hX
  have hZC : Z ∈ L.glLie := L.glLieZero_le hZ
  obtain ⟨c, hcC, hcZ⟩ := hZexp hZC
  obtain ⟨g, hgY⟩ := hYexp (mem_lieCentralizer.mp hYt').1
  obtain ⟨hZr', hYr⟩ := hΦ.isRegularSS_of_isRegularSS_add t hZ hYt' hXr
  -- `c` and `t g` are regular
  have hcr : (⟨c, hcC⟩ : ↥L.glPart) ∈ regularSet L.glPart L.glLie := by
    change IsRegularSS L.glLie (c : d.ambient)
    rw [hcZ]; exact hregC _ hZr hZr'
  have htg : (((t * g : ↥d'.G) : d'.ambientˣ) : d'.ambient) =
      ((t : d'.ambientˣ) : d'.ambient) * expA F Y := by rw [← hgY]; rfl
  have hgr : t * g ∈ regularSet d'.G d'.lie := hregt Y hYt hYt' hYr _ htg
  -- `ι(t) e^X = e^Z · ι(t e^Y)`
  have hyeq : y = Subgroup.inclusion L.glPart_le ⟨c, hcC⟩ * hΦ.grpHom (t * g) := by
    refine Subtype.ext (Units.ext (hy.trans ?_))
    change Φ ((t : d'.ambientˣ) : d'.ambient) * _ =
      (c : d.ambient) * Φ (((t * g : ↥d'.G) : d'.ambientˣ) : d'.ambient)
    rw [htg, map_mul, map_expA_of_algHom_injective Φ hΦ.injective,
      hadd _ hZa _ hYa (hΦ.commute_of_mem_glLie hZC Y), ← mul_assoc, ← mul_assoc,
      ← hcZ, (hΦ.commute_of_mem_glPart hcC _).eq]
  -- multiply the two expansions and compare the terms (`jHat_nilOrbitProd`)
  rw [hyeq, hθ _ hcr _ hgr, hCexp _ hZω (mem_lieCentralizer.mpr ⟨hZC, by simp⟩)
    ((congrArg (IsRegularSS · Z) (lieCentralizer_one L.glLie)).mpr hZr') ⟨c, hcC⟩
    (by rw [hcZ]; simp),
    h'exp Y hYω hYt' hYr _ htg, TauCeti.finsum_mul_finsum, ← finsum_comp_equiv (hΦ.nilOrbitProd t)]
  refine finsum_congr fun O => ?_
  dsimp only
  rw [Equiv.symm_apply_apply]
  refine Eq.trans (mul_mul_mul_comm _ _ _ _) (congrArg _ ?_)
  exact (hΦ.jHat_nilOrbitProd t ψ ht O.1 O.2 hZ hYt' hXr).symm

/-- **The germ of a product on the Levi subgroup is the product of the germs**:
`c_{θ, O₁ + ι O₂}(ι t) = c_{θ_C, O₁}(1) c_{θ̃, O₂}(t)` (Waldspurger, arXiv 0904.0314, §7.2 (4),
for special orthogonal groups; used in Thesis §7.3).

`germ` is `0` off the regular orbits, and `O₁ + ι O₂` is regular iff `O₁` and `O₂` are
(`nilOrbitProd_mem_nilReg_iff`), so otherwise the identity is `0 = 0`.

Proof: `hasGermExpansion_levi_prod` for the coefficients that `germ` chooses on `C` and `G̃`, and
uniqueness of the regular germs on `M` (`germ_unique_levi`). -/
theorem germ_levi_prod (hΦ : L.IsLeviMap Φ) (ψ : NontrivialAddChar F) (t : ↥d'.G)
    (ht : IsSS F ((t : d'.ambientˣ) : d'.ambient))
    {θ : ↥L.Mamb → ℂ} {θC : ↥L.glPart → ℂ} {θ' : ↥d'.G → ℂ}
    (hθ : ∀ c ∈ regularSet L.glPart L.glLie, ∀ g ∈ regularSet d'.G d'.lie,
      θ (Subgroup.inclusion L.glPart_le c * hΦ.grpHom g) = θC c * θ' g)
    (hC : ∃ c, HasGermExpansion L.glPart L.glLie d.bilin ψ θC 1 c)
    (h' : ∃ c, HasGermExpansion d'.G d'.lie d'.bilin ψ θ' t c)
    (O₁ : NilOrbit (grpCentralizer L.glPart (1 : ↥L.glPart))
      (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)))
    (O₂ : NilOrbit (grpCentralizer d'.G t)
      (lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient))) :
    germ L.Mamb L.lie d.bilin ψ θ (hΦ.grpHom t) (hΦ.nilOrbitProd t (O₁, O₂)) =
      germ L.glPart L.glLie d.bilin ψ θC 1 O₁ * germ d'.G d'.lie d'.bilin ψ θ' t O₂ := by
  have hexp := hΦ.hasGermExpansion_levi_prod ψ t ht hθ hC.choose_spec h'.choose_spec
  have hyss : IsSS F (((hΦ.grpHom t : ↥L.Mamb) : d.ambientˣ) : d.ambient) := isSS_algHom _ ht
  have hiff := hΦ.nilOrbitProd_mem_nilReg_iff t O₁ O₂
  by_cases h₁ : O₁ ∈ NilReg _ _
  · by_cases h₂ : O₂ ∈ NilReg _ _
    · rw [germ_levi_eq_of_hasGermExpansion L ψ hyss
        (L.restrictForm_lieCentralizer_nondegenerate _ hyss) hexp (hiff.mpr ⟨h₁, h₂⟩),
        Equiv.symm_apply_apply]
      simp only [germ, h₁, h₂, hC, h', ↓reduceIte, ↓reduceDIte]
    · rw [germ, ite_eq_right fun h => h₂ (hiff.mp h).2, germ.eq_def d'.G, ite_eq_right h₂,
        mul_zero]
  · rw [germ, ite_eq_right fun h => h₁ (hiff.mp h).1, germ.eq_def L.glPart, ite_eq_right h₁,
      zero_mul]

/-- **The trace form is nondegenerate on `𝔠`** whenever there is a Levi map `Φ`
(`isIdealSum_levi`, `restrictForm_nondegenerate_left`, `restrictForm_glLie_nondegenerate`). -/
theorem nondegenerate_restrictForm_glLie (hΦ : L.IsLeviMap Φ) :
    (restrictForm L.glLie d.bilin).Nondegenerate :=
  restrictForm_glLie_nondegenerate
    ((hΦ.isIdealSum_levi 1).restrictForm_nondegenerate_left
      (hΦ.forall_bilin_glLieZero_lieMap 1)
      (L.restrictForm_lieCentralizer_nondegenerate (hΦ.grpHom 1) (isSS_algHom Φ (isSS_one F))))

end IsLeviMap

end GGPData.FlagLeviDatum

end GSpinGGP
