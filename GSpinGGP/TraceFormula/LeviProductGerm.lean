/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LeviGLPart
import GSpinGGP.TraceFormula.FixCentralizerProduct
import GSpinGGP.TraceFormula.SOLieProductGerm
import GSpinGGP.TraceFormula.JHatIdealSumFactor
import GSpinGGP.TraceFormula.JHatCentralRestrict
import GSpinGGP.TraceFormula.GermHomogeneous
import GSpinGGP.TraceFormula.MGeom
import GSpinGGP.Literature.GermUniqueLevi
import GSpinGGP.Literature.HarishChandraLevi
import GSpinGGP.Literature.SmoothRepresentations

/-!
# The germ of a product function on a Levi subgroup

Let `M` be the Levi subgroup of `G` attached to a flag Levi datum `L`, `G̃` the group of the
weight-zero spaces, `ι : G̃(F) → M(F)` the embedding given by an algebra map `Φ` (`IsLeviMap`), and
`C` the `GL`-part of `M` (`glPart`), so that `M(F) = C · ι(G̃(F))` (Thesis §5.1.2, §9.3
(9.3.4)–(9.3.6)).

* `IsLeviMap.isIdealSum_levi`: `𝔩_{ι t} = glLieZero ⊕ Φ(𝔤̃_t)`, commuting ideals on which
  `M_{ι t} = C · ι(G̃_t)` acts independently;
* `IsLeviMap.nilOrbitProd`: `Nil(𝔠) × Nil(𝔤̃_t) ≃ Nil(𝔩_{ι t})`, `(N₁, N₂) ↦ N₁ + Φ N₂`;
* `IsLeviMap.hasGermExpansion_levi_prod`: if `θ(c · ι g) = θ_C(c) θ̃(g)` on regular elements, the
  products of the coefficients of `θ_C` at `1` and of `θ̃` at `t` expand `θ` at `ι t`;
* `IsLeviMap.germ_levi_prod`: `c_{θ, O₁ + ι O₂}(ι t) = c_{θ_C, O₁}(1) c_{θ̃, O₂}(t)`;
* `IsLeviMap.characterOn_levi_eq_mul`: the character of an irreducible unitary `σ` of `M(F)`
  containing `σ̃` along `ι` is such a product.

Sources: Beuzart-Plessis, Astérisque 418, §4.1, §4.5, §4.7; Waldspurger, *Une formule
intégrale reliée à la conjecture locale de Gross-Prasad, 2e partie*, arXiv 0904.0314, §7.2; Thesis
§9.3.
-/

noncomputable section

open Module CliffordAlgebra Topology MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP.GGPData.FlagLeviDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}
  {L : d.FlagLeviDatum} {d' : GGPData F} {Φ : d'.ambient →ₐ[F] d.ambient}

namespace IsLeviMap

/-- **`Φ(𝔤̃_t)` is closed under Jordan parts** (`exists_jordan_lie` in `d'`: the parts of
`Y ∈ 𝔤̃_t` commute with `t`). -/
theorem exists_jordan_lieMap (hΦ : L.IsLeviMap Φ) (t : ↥d'.G) {a : d.ambient}
    (ha : a ∈ hΦ.lieMap t) :
    ∃ s ∈ hΦ.lieMap t, ∃ n ∈ hΦ.lieMap t,
      IsSS F s ∧ IsNilpotent n ∧ Commute s n ∧ a = s + n := by
  obtain ⟨Y, hY, rfl⟩ := (hΦ.mem_lieMap t).mp ha
  obtain ⟨hYl, hYt⟩ := mem_lieCentralizer.mp hY
  obtain ⟨s, hs, n, hn, hss, hnil, rfl, hsn⟩ := d'.exists_jordan_lie hYl
  have hst := hsn _ (show Commute (s + n) _ from hYt.symm)
  have hcsn : Commute s n := by
    have := (hsn _ (Commute.refl (s + n))).2.symm
    rw [show s = s + n - n by rw [add_sub_cancel_right]]
    exact this.sub_left (Commute.refl n)
  exact ⟨Φ s, (hΦ.mem_lieMap t).mpr ⟨s, mem_lieCentralizer.mpr ⟨hs, hst.1.eq.symm⟩, rfl⟩,
    Φ n, (hΦ.mem_lieMap t).mpr ⟨n, mem_lieCentralizer.mpr ⟨hn, hst.2.eq.symm⟩, rfl⟩,
    isSS_algHom _ hss, hnil.map _, hcsn.map _, map_add _ _ _⟩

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
independently, `C` on the first and `G̃_t` on the second (Thesis §9.3 (9.3.4)–(9.3.6)). -/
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
  · obtain ⟨hXl, hXt⟩ := mem_lieCentralizer.mp hX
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
  · obtain ⟨c, hc, h, -, rfl⟩ := hΦ.exists_mul_eq_of_mem_grpCentralizer t hg
    rw [hconj₁ c hc h Y hY]
    exact L.conj_mem_glLieZero hc hY
  · obtain ⟨c, hc, h, hh, rfl⟩ := hΦ.exists_mul_eq_of_mem_grpCentralizer t hg
    obtain ⟨Z, hZ, rfl⟩ := (hΦ.mem_lieMap t).mp hY
    rw [hconj₂ c hc h Z]
    exact (hΦ.mem_lieMap t).mpr
      ⟨_, conj_mem_lieCentralizer (fun k hk Y hY => d'.conj_mem_lie ⟨k, hk⟩ hY) hh hZ, rfl⟩
  · obtain ⟨c₁, hc₁, h₁, -, rfl⟩ := hΦ.exists_mul_eq_of_mem_grpCentralizer t hg₁
    obtain ⟨c₂, hc₂, h₂, hh₂, rfl⟩ := hΦ.exists_mul_eq_of_mem_grpCentralizer t hg₂
    refine ⟨c₁ * (hΦ.grpHom h₂ : d.ambientˣ), Subgroup.mul_mem _
      (hΦ.glPart_le_grpCentralizer t hc₁) (hΦ.grpHom_mem_grpCentralizer t hh₂),
      fun Y hY => ?_, fun Y hY => ?_⟩
    · rw [hconj₁ c₁ hc₁ h₂ Y hY, hconj₁ c₁ hc₁ h₁ Y hY]
    · obtain ⟨Z, -, rfl⟩ := (hΦ.mem_lieMap t).mp hY
      rw [hconj₂ c₁ hc₁ h₂ Z, hconj₂ c₂ hc₂ h₂ Z]

/-- **`Nil(𝔠) × Nil(𝔤̃_t) ≃ Nil(𝔩_{ι t})`**, `(N₁, N₂) ↦ N₁ + Φ N₂`.  Construction: nilpotent
elements of `𝔠 = (F × F) ⊕ glLieZero` lie in `glLieZero`, `M_{ι t} = C · ι(G̃_t)` has the orbits of
`C` on `glLieZero` and those of `G̃_t` on `Φ(𝔤̃_t)`, and `IsIdealSum.nilOrbitEquiv` for
`isIdealSum_levi`. -/
def nilOrbitProd (hΦ : L.IsLeviMap Φ) (t : ↥d'.G) :
    (NilOrbit (grpCentralizer L.glPart (1 : d.ambientˣ))
        (lieCentralizer L.glLie ((1 : d.ambientˣ) : d.ambient)) ×
      NilOrbit (grpCentralizer d'.G (t : d'.ambientˣ))
        (lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient))) ≃
      NilOrbit (grpCentralizer L.Mamb (hΦ.grpHom t : d.ambientˣ))
        (lieCentralizer L.lie ((hΦ.grpHom t : d.ambientˣ) : d.ambient)) := sorry

/-- **The product of two germ expansions is a germ expansion on the Levi subgroup** (Thesis §9.3;
Waldspurger, arXiv 0904.0314, §7.2): if `θ(c · ι g) = θ_C(c) θ̃(g)` on regular
elements, `θ_C` has the expansion `c_C` at `1` and `θ̃` the expansion `c'` at `t`, then
`O₁ + ι O₂ ↦ c_C(O₁) c'(O₂)` expands `θ` at `ι t`.

Proof: for `X = Z + Φ Y` small in `𝔩_{ι t} = 𝔠 + Φ(𝔤̃_t)`, `ι(t) e^X = e^Z · ι(t e^Y)`, and
`ĵ(O₁ + ι O₂, X) = ĵ(O₁, Z) ĵ(O₂, Y)` (`IsIdealSum.jHat_sumEquiv_of_forall`). -/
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
  sorry

/-- **The germ of a product on the Levi subgroup is the product of the germs**:
`c_{θ, O₁ + ι O₂}(ι t) = c_{θ_C, O₁}(1) c_{θ̃, O₂}(t)` (Thesis §9.3; BP §4.5).

Proof: `hasGermExpansion_levi_prod` and uniqueness of the regular germs on `M`, `C` and `G̃`
(`germ_unique_levi`; on `C` from `M`, multiplying by a fixed regular orbit of `𝔤̃_t`). -/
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
  sorry

/-- **The character of an irreducible unitary representation of `M(F)` containing `σ̃` along `ι` is
a product**: `θ_σ(c · ι g) = θ_{ρ_C}(c) θ_{σ̃}(g)` on regular elements, for an
irreducible admissible representation `ρ_C` of the `GL`-part `C` (the factor `σ^{GL}` of Thesis §9.3), whenever the
character of `ρ_C` is given by a function continuous on the regular set.

Proof: `σ^∞` pulled back to `C × G̃(F)` along `(c, g) ↦ c · ι g` is irreducible admissible, hence
`ρ_C ⊠ ρ̃` (`flath_tensor_decomposition`), with `ρ̃ ≅ σ̃^∞` by projecting the embedding of `σ̃` to
the second factor; at a regular element both characters are the traces of `e_K ρ(x)` for small `K`,
which are multiplicative. -/
theorem characterOn_levi_eq_mul (hΦ : L.IsLeviMap Φ) (σ : UnitaryRep ↥L.Mamb)
    (σ' : UnitaryRep ↥d'.G) (hσ : σ.IsIrreducible) (hσ' : σ'.IsIrreducible)
    (T : σ'.H →ₗᵢ[ℂ] σ.H) (hT : ∀ g v, T (σ'.ρ g v) = σ.ρ (hΦ.grpHom g) (T v)) :
    ∃ (VC : Type) (_ : AddCommGroup VC) (_ : Module ℂ VC) (ρC : Representation ℂ ↥L.glPart VC),
      ρC.IsIrreducible ∧ ρC.IsAdmissible ∧
      ((∃ θC, ρC.IsCharacterOf θC ∧ ContinuousOn θC (regularSet L.glPart L.glLie)) →
        ∀ c ∈ regularSet L.glPart L.glLie, ∀ g ∈ regularSet d'.G d'.lie,
          characterOn σ (regularSet L.Mamb L.lie)
              (Subgroup.inclusion L.glPart_le c * hΦ.grpHom g) =
            ρC.characterOn (regularSet L.glPart L.glLie) c * charG d' σ' g) := by
  sorry

end IsLeviMap
end GSpinGGP.GGPData.FlagLeviDatum
