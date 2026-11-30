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
such that `Ad(g)` commutes with `Gal(F̄/F)` on the centralizer of `x̄` (`hrW`, `hrV`). Let `ι`
be `Ad(g)` on `𝔤_x(F)` (`transL`, factor by factor). If `ι Y = Y'` for nilpotent `Y, Y' ∈ 𝔤_x(F)`, then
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

/-! ### The trivial transport `g = 1` -/

section Trivial

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- `C(id) = id` on `C(V_F̄)`. -/

theorem map_refl_baseChange (Q : QuadraticForm F V) :
    CliffordAlgebra.map (QuadraticMap.IsometryEquiv.refl
      (Q.baseChange (AlgebraicClosure F))).toIsometry = AlgHom.id _ _ :=
  CliffordAlgebra.map_id _

/-- `Ad(1) ∘ C(id) = id`. -/
theorem psiA_refl_one (Q : QuadraticForm F V)
    (a : CliffordAlgebra (Q.baseChange (AlgebraicClosure F))) :
    psiA (QuadraticMap.IsometryEquiv.refl _) (1 : (CliffordAlgebra _)ˣ) a = a := by
  simp [psiA, map_refl_baseChange]

/-- `g = 1` satisfies the rationality clause. -/
theorem ratAt_refl_one (Q : QuadraticForm F V) (y : (CliffordAlgebra Q)ˣ) :
    RatAt (QuadraticMap.IsometryEquiv.refl _)
      (1 : (CliffordAlgebra (Q.baseChange (AlgebraicClosure F)))ˣ) y := by
  intro σ z _ _
  simp [cliffUnits, map_refl_baseChange]

/-- The transport for `g = 1` is the identity. -/
theorem transL_refl_one (Q : QuadraticForm F V) (Z : CliffordAlgebra Q) :
    transL (QuadraticMap.IsometryEquiv.refl _)
      (1 : (CliffordAlgebra (Q.baseChange (AlgebraicClosure F)))ˣ) Z = Z := by
  simp only [transL, LinearMap.comp_apply, psiL_apply, bcHomL_apply, psiA_refl_one]
  exact bcRetract_bcHom Z

end Trivial

namespace GGPData

variable (d : GGPData F)

/-- **`germ_eq_germ_of_ratAt` up to `G_x(F)`-conjugacy**: if `ι Y` is `G_x(F)`-conjugate to `Y'`
then `c_{θ,O_{Y'}}(x) = c_{θ,O_Y}(x)`. -/
theorem germ_eq_germ_of_ratAt_conj (ψ : NontrivialAddChar F) (θ : ↥d.G → ℂ)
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
    (hYY' : ∃ γ ∈ grpCentralizer d.G (x : d.ambientˣ),
      ((γ : d.ambientˣ) : d.ambient) * (transL (QuadraticMap.IsometryEquiv.refl _) gW).prodMap
        (transL (QuadraticMap.IsometryEquiv.refl _) gV) Y.1 * ((γ⁻¹ : d.ambientˣ) : d.ambient) =
          Y'.1) :
    germ d.G d.lie d.bilin ψ θ x (Quotient.mk _ Y') =
      germ d.G d.lie d.bilin ψ θ x (Quotient.mk _ Y) := by
  set φW := QuadraticMap.IsometryEquiv.refl (d.QW.baseChange (AlgebraicClosure F))
  set φV := QuadraticMap.IsometryEquiv.refl (d.QV.baseChange (AlgebraicClosure F))
  let ι := prodCentralizerIso (d₁ := d) (d₂ := d) (φW := φW) (φV := φV) (x₁ := x) (y₂ := x)
    hgW hgV hrW hrV hcW hcV
  have hιlin : ι.lin = (transL φW gW).prodMap (transL φV gV) :=
    prodCentralizerIso_lin (d₁ := d) (d₂ := d) (φW := φW) (φV := φV) (x₁ := x) (y₂ := x)
      hgW hgV hrW hrV hcW hcV
  have hm : (transL φW gW).prodMap (transL φV gV) Y.1 ∈
      lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient) := by
    rw [← hιlin]; exact ι.bijOn.mapsTo Y.2.1
  have hn : IsNilpotent ((transL φW gW).prodMap (transL φV gV) Y.1) := by
    rw [← hιlin]; exact (ι.isNilpotent_iff _ Y.2.1).mpr Y.2.2
  let Y'' : {X : d.ambient // X ∈ lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient) ∧
      IsNilpotent X} := ⟨_, hm, hn⟩
  have h1 := GSpinGGP.germ_eq_germ_of_ratAt d ψ θ hθ hstab x hx hgW hgV hrW hrV hcW hcV Y Y'' rfl
  have h2 : (Quotient.mk (nilSetoid _ _) Y'' : NilOrbit (grpCentralizer d.G (x : d.ambientˣ))
      (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) = Quotient.mk _ Y' := by
    obtain ⟨γ, hγ, hγY⟩ := hYY'
    exact Quotient.sound ⟨γ, hγ, hγY⟩
  rw [← h2, h1]

end GGPData

end GSpinGGP
