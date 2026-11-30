/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.GermTransfer

/-!
# Germs of stable quasi-characters and rational automorphisms of `G_x`

Let `x ∈ G(F)` be semisimple and `g = (g_W, g_V) ∈ GSpin(W)(F̄) × GSpin(V)(F̄)` centralize `x̄` with
`Ad(g)` defined over `F` on the centralizer of `x̄` (`TorusTransfer.RatAt`, the rationality clause
of strong stable conjugacy). Then `ι = Ad(g)` is an isomorphism of descent data at `x`
(`prodCentralizerIso` with `ψ = id`), `x e^X` and `x e^{ι X}` are stably conjugate for `X ∈ 𝔤_x(F)`
small and regular, and so for a stable quasi-character `θ` the germs satisfy
`c_{θ, ι O}(x) = c_{θ, O}(x)` (`germ_eq_germ_of_ratAt`). This is the formal half of the
independence of the regular germs of `θ` from the regular orbit (`germ_eq_germ_of_stable`): what
remains is that such `g` act transitively on `Nil_reg(𝔤_x)` (for quasi-split `G` and `x = 1`,
BP Astérisque 418, proof of (3.4.7), p. 71, via the adjoint group).
-/

open Topology Filter

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

open TorusTransfer HarishChandra

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]

/-- **The germs of a stable quasi-character are invariant under rational `Ad(g)`, `g ∈ G_x(F̄)`.**
Let `θ` be a quasi-character on `G(F)` that is stable on the regular set (`hstab`), `x ∈ G(F)`
semisimple, and `g_W ∈ GSpin(W)(F̄)`, `g_V ∈ GSpin(V)(F̄)` commuting with `x̄` (`hcW`, `hcV`)
such that `Ad(g)` commutes with `Gal(F̄/F)` on the centralizer of `x̄` (`hrW`, `hrV`). Let `ι` be `Ad(g)` on
`𝔤_x(F)` (`transL`, factor by factor). If `ι Y = Y'` for nilpotent `Y, Y' ∈ 𝔤_x(F)`, then
`c_{θ,O_{Y'}}(x) = c_{θ,O_Y}(x)`.

Proof: `ι` underlies an isomorphism of descent data at `x` (`prodCentralizerIso`, `ψ = id`); for
`X ∈ 𝔤_x(F)` small and regular, `x e^X` and `x e^{ι X}` are regular
(`exists_nhds_isRegularSS_mul_expA`) and `g (x e^X) g⁻¹ = x e^{ι X}` (`prodTransL_conj`,
`prodTransL_expA`), so `θ(x e^{ι X}) = θ(x e^X)` by stability, and
`germ_eq_germ_of_centralizerIso` applies with `θ' = θ`. -/
theorem germ_eq_germ_of_ratAt (d : GGPData F) (ψ : NontrivialAddChar F) (θ : ↥d.G → ℂ)
    (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ)
    (hstab : ∀ x ∈ regularSet d.G d.lie, ∀ x' ∈ regularSet d.G d.lie,
      d.StablyConj x x' → θ x = θ x')
    (x : ↥d.G) (hx : IsSS F ((x : d.ambientˣ) : d.ambient))
    {gW : (CliffordAlgebra (d.QW.baseChange (AlgebraicClosure F)))ˣ}
    {gV : (CliffordAlgebra (d.QV.baseChange (AlgebraicClosure F)))ˣ}
    (hgW : gW ∈ GSpin (d.QW.baseChange (AlgebraicClosure F)))
    (hgV : gV ∈ GSpin (d.QV.baseChange (AlgebraicClosure F)))
    (hrW : RatAt (QuadraticMap.IsometryEquiv.refl _) gW
      ((d.fst x : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ))
    (hrV : RatAt (QuadraticMap.IsometryEquiv.refl _) gV
      ((d.snd x : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ))
    (hcW : psiA (QuadraticMap.IsometryEquiv.refl _) gW (bcHom d.QW
      (((d.fst x : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) =
        bcHom d.QW (((d.fst x : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hcV : psiA (QuadraticMap.IsometryEquiv.refl _) gV (bcHom d.QV
      (((d.snd x : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) =
        bcHom d.QV (((d.snd x : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV))
    (Y Y' : {X : d.ambient // X ∈ lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient) ∧
      IsNilpotent X})
    (hYY' : (transL (QuadraticMap.IsometryEquiv.refl _) gW).prodMap
      (transL (QuadraticMap.IsometryEquiv.refl _) gV) Y.1 = Y'.1) :
    germ d.G d.lie d.bilin ψ θ x (Quotient.mk _ Y') =
      germ d.G d.lie d.bilin ψ θ x (Quotient.mk _ Y) := by
  set φW := QuadraticMap.IsometryEquiv.refl (d.QW.baseChange (AlgebraicClosure F))
  set φV := QuadraticMap.IsometryEquiv.refl (d.QV.baseChange (AlgebraicClosure F))
  let ι := prodCentralizerIso (d₁ := d) (d₂ := d) (φW := φW) (φV := φV) (x₁ := x) (y₂ := x)
    hgW hgV hrW hrV hcW hcV
  have hιlin : ι.lin = (transL φW gW).prodMap (transL φV gV) :=
    prodCentralizerIso_lin (d₁ := d) (d₂ := d) (φW := φW) (φV := φV) (x₁ := x) (y₂ := x)
      hgW hgV hrW hrV hcW hcV
  have hO : ι.nilOrbitEquiv d.conj_mem_lie_of_mem (Quotient.mk _ Y) = Quotient.mk _ Y' := by
    change Quotient.mk _ (ι.nilMap Y) = _
    congr 1
    exact Subtype.ext (by change ι.lin Y.1 = Y'.1; rw [hιlin]; exact hYY')
  rw [← hO]
  refine germ_eq_germ_of_centralizerIso d d ψ θ θ hθ x x hx hx ι ?_ _
  obtain ⟨U₁, hU₁, hreg₁⟩ := exists_nhds_isRegularSS_mul_expA F d.lie hx (Units.isUnit _)
  have hexpG := eventually_expA_mem_G d
  set f : d.ambient →ₗ[F] d.ambient := (transL φW gW).prodMap (transL φV gV)
  have hfc : Continuous f := IsModuleTopology.continuous_of_linearMap f
  have hU₁' : f ⁻¹' U₁ ∈ 𝓝 (0 : d.ambient) :=
    hfc.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hU₁)
  refine ⟨U₁ ∩ f ⁻¹' U₁ ∩ {X | X ∈ d.lie → ∃ e : ↥d.G, ((e : d.ambientˣ) : d.ambient) = expA F X},
    inter_mem (inter_mem hU₁ hU₁') hexpG, ?_⟩
  rintro X ⟨⟨hX₁, hX₂⟩, hX₃⟩ hXc hXr y' hy'
  have hXS := (prodTransL_mem_lieCentralizer (d₁ := d) (d₂ := d) (φW := φW)
    (φV := φV) (x₁ := x) (y₂ := x) hgW hgV hrW hrV hcW hcV hXc).1
  obtain ⟨e, he⟩ := hX₃ (mem_lieCentralizer.mp hXc).1
  obtain ⟨hfexp, heS⟩ := prodTransL_expA hXS
  have hιX : ι.lin X = f X := by rw [hιlin]
  refine ⟨x * e, by rw [Subgroup.coe_mul, Units.val_mul, he], ?_⟩
  have hz : x * e ∈ regularSet d.G d.lie := by
    change IsRegularSS d.lie _
    rw [Subgroup.coe_mul, Units.val_mul, he]
    exact hreg₁ X hX₁ hXc hXr
  have hy'r : y' ∈ regularSet d.G d.lie := by
    change IsRegularSS d.lie _
    rw [hy', hιX]
    have hm := ι.bijOn.mapsTo hXc
    have hr := (ι.isRegularSS_iff X hXc).mpr hXr
    rw [hιX] at hm hr
    exact hreg₁ (f X) hX₂ hm hr
  have hy'' : ((y' : d.ambientˣ) : d.ambient) =
      ((x : d.ambientˣ) : d.ambient) * f (expA F X) := by
    rw [hy', hιX, hfexp]
  have h := prodTransL_conj (d₁ := d) (d₂ := d) (φW := φW) (φV := φV)
    (x₁ := x) (y₂ := x) (z := x * e) hcW hcV heS
    (by rw [Subgroup.coe_mul, Units.val_mul, he]) hy''
  exact (hstab _ hz _ hy'r ⟨⟨gW, hgW, h.1⟩, ⟨gV, hgV, h.2⟩⟩).symm

end GSpinGGP
