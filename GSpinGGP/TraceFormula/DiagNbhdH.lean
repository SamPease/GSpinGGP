/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DiagNbhdScalar

/-!
# Product good domains at `diag x` and the subgroup `H`

For `x ∈ GSpin(W)(F)` semisimple, `s = diag x ∈ H(F)`, and a product good domain
`Ω_x = centProdSet Ω' Ω''` at `s`:

* `IsDiagScalarDomain.centProdSet_inter_H`: `Ω_x ∩ H(F) = ι(Ω' ∩ H'_x(F)) · diag(Ω'')`, the
  decomposition `Ω_x ∩ H_x(F) = (Ω'_x ∩ H'_x(F)) × Ω''_x` of Beuzart-Plessis, Astérisque 418,
  proof of Prop 11.6.1, p. 251 (for `GSpin` it needs the scalar clauses `IsDiagScalarDomain`,
  since `centProd` has a kernel of scalars);
* `IsDiagProductDomain.mem_centralizerModAG_inf_H`: `h y h⁻¹ = c z` with `h ∈ H(F)`,
  `y, z ∈ Ω_x ∩ H(F)`, `c ∈ A_{G,H}(F)` forces `h ∈ Z̃_G(s) ∩ H(F)`;
* `sign_eq_of_mem_H`: the sign `(ε₁, ε₂)` of `w ∈ Z̃_G(s) ∩ H(F)` is diagonal, and
  `IsDiagSignStable.inter_H`: twisted stability passes to `Ω_x ∩ H(F)` for such `w`;
* `conj_mul_mem_AG_mul_conjSat_inter_H`: `(A_{G,H}(F) · (Ω_x ∩ H(F)))^{H(F)} ⊆ Ω ∩ H(F)` for
  `Ω = A_G(F) · Ω_x^{G(F)}`;
* `diag_fst_mem_AG_mul_conjSat`: for `g ∈ Ω`, `diag(g_W)` lies in
  `(A_{G,H}(F) · (Ω_x ∩ H(F)))^{H(F)}` when `Ω_x` is stable under `y ↦ diag(y_W)`
  (`diag_fst_mem_centProdSet`; such product domains exist, `TraceFormula/DiagNbhdLevi.lean`); so
  the reverse inclusion holds on the diagonal elements of `H(F)` (`diag_mem_AG_mul_conjSat`), and
  `AG_mul_conjSat_inter_H_eq_of_r_eq_zero` gives the equality
  `Ω ∩ H(F) = (A_{G,H}(F) · (Ω_x ∩ H(F)))^{H(F)}` when `N = 1` (`r = 0`).  The equality for all
  `r` is `AG_mul_conjSat_inter_H_eq` (`TraceFormula/DiagNbhdHContract.lean`);
* `index_centralizer_inf_H`: `[Z̃_G(diag x) ∩ H(F) : Z_G(diag x)(F) ∩ H(F)] = |C_x|`, the index
  in Beuzart-Plessis's (3.2.5) at `H/A_{G,H}`.
-/

noncomputable section

open Filter Topology Pointwise Set

namespace GSpinGGP

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section Inter

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}

/-- **`Ω_x ∩ H(F) = ι(Ω' ∩ H'_x(F)) · diag(Ω'')`** (Beuzart-Plessis, Astérisque 418, proof of
Prop 11.6.1, p. 251: `Ω_x ∩ H_x(F) = (Ω'_x ∩ H'_x(F)) × Ω''_x`).  An element
`ι(g') (t₁, incl t₂)` of `H` has `t₂ = c t₁` and equals `ι(g' (1, c)) diag t₁`
(`exists_centProd_eq_fixEmbed_mul_diag`); rigidity of `Ω''` gives `c ∈ C`, and stability of
`Ω'` gives `g' (1, c) ∈ Ω'`. -/
theorem IsDiagScalarDomain.centProdSet_inter_H {C : Subgroup Fˣ}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (hc : d.IsDiagScalarDomain hx C Ω' Ω'') :
    d.centProdSet hx Ω' Ω'' ∩ (d.H : Set ↥d.G) =
      (fun p : ↥(d.restrictFix x hx).G × ↥(d.torusOf x) =>
        d.fixEmbed hx p.1 * d.diag (p.2 : ↥(GSpin d.QW))) ''
        ((Ω' ∩ ((d.restrictFix x hx).H : Set ↥(d.restrictFix x hx).G)) ×ˢ Ω'') := by
  ext y
  constructor
  · rintro ⟨⟨⟨g', t₁, t₂⟩, ⟨hg', ht₁, ht₂⟩, rfl⟩, hH⟩
    obtain ⟨c, hc2, hh', e⟩ := d.exists_centProd_eq_fixEmbed_mul_diag hx g' (t₁, t₂) hH
    have ht : t₂ = d.txScalar x c * t₁ := Subtype.ext (by
      rw [Subgroup.coe_mul, coe_txScalar, hc2]
      exact (Subgroup.mem_center_iff.mp (scalarGSpin_mem_center d.QW c) _))
    have hcC : c ∈ C := hc.mem_of_txScalar_mul_mem_right c t₁ ht₁ (ht ▸ ht₂)
    have hΩ : g' * (d.restrictFix x hx).scalarPair 1 c ∈ Ω' := by
      rw [Subgroup.mem_center_iff.mp ((d.restrictFix x hx).AG_le_center
        ((d.restrictFix x hx).scalarPair_mem_AG 1 c)) g']
      exact hc.scalarPair_mul_mem_left 1 C.one_mem c hcC g' hg'
    exact ⟨(_, t₁), ⟨⟨hΩ, hh'⟩, ht₁⟩, e.symm⟩
  · rintro ⟨⟨h', t⟩, ⟨⟨hh'Ω, hh'H⟩, ht⟩, rfl⟩
    refine ⟨⟨(h', (t, t)), ⟨hh'Ω, ht, ht⟩, ?_⟩, ?_⟩
    · rw [centProd_apply]; rfl
    · exact d.H.mul_mem (d.fixEmbed_H hx hh'H) (d.diag_mem_H _)

/-- **The fibres of `Ω_x ∩ H(F)` modulo `A_{G,H}(F)`**: if `h ∈ H(F)` conjugates `y ∈ Ω_x` to
`c z` with `z ∈ Ω_x` and `c ∈ A_{G,H}(F)`, then `h ∈ Z̃_G(diag x) ∩ H(F)`. -/
theorem IsDiagProductDomain.mem_centralizerModAG_inf_H [IsUltrametricDist F] {N : Set ↥d.G}
    {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (h : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') {g c y z : ↥d.G} (hg : g ∈ d.H)
    (hc : c ∈ d.AGH) (hy : y ∈ d.centProdSet hx Ω' Ω'') (hz : z ∈ d.centProdSet hx Ω' Ω'')
    (e : g * y * g⁻¹ = c * z) : g ∈ d.centralizerModAG (d.diag x) ⊓ d.H :=
  ⟨h.mem_centralizerModAG g c (d.AGH_le_AG hc) y hy z hz e, hg⟩

variable (x) in
/-- **The sign of an element of `Z̃_G(diag x) ∩ H(F)` is diagonal**: `w (diag x) w⁻¹ =
(ε₁, ε₂) diag x` with `w ∈ H(F)` forces `ε₁ = ε₂` (the pair `(ε₁, ε₂)` lies in `H`, so
`ε₁⁻¹ ε₂ ∈ N` is a unipotent scalar). -/
theorem sign_eq_of_mem_H {w : ↥d.G} (hw : w ∈ d.H) {ε₁ ε₂ : Fˣ}
    (hε : w * d.diag x * w⁻¹ = d.scalarPair ε₁ ε₂ * d.diag x) : ε₁ = ε₂ := by
  have hs : d.scalarPair ε₁ ε₂ ∈ d.H := by
    have e : d.scalarPair ε₁ ε₂ = w * d.diag x * w⁻¹ * (d.diag x)⁻¹ := by rw [hε]; group
    rw [e]
    exact d.H.mul_mem (d.H.mul_mem (d.H.mul_mem hw (d.diag_mem_H x)) (d.H.inv_mem hw))
      (d.H.inv_mem (d.diag_mem_H x))
  have hN : d.nPart (d.scalarPair ε₁ ε₂) ∈ d.N := hs
  have e : d.nPart (d.scalarPair ε₁ ε₂) = scalarGSpin d.QV (ε₁⁻¹ * ε₂) := by
    change (d.incl (scalarGSpin d.QW ε₁))⁻¹ * scalarGSpin d.QV ε₂ = _
    rw [incl_scalarGSpin, ← map_inv, ← map_mul]
  rw [e] at hN
  exact inv_mul_eq_one.mp (eq_one_of_scalarGSpin_mem_flagUnip hN)

/-- **Twisted stability passes to `S ∩ H(F)`** for `w ∈ Z̃_G(diag x) ∩ H(F)`: then
`a = w (diag x) w⁻¹ (diag x)⁻¹ ∈ H(F)`. -/
theorem IsDiagSignStable.inter_H {S : Set ↥d.G} (h : d.IsDiagSignStable x S) {w : ↥d.G}
    (hw : w ∈ d.centralizerModAG (d.diag x)) (hwH : w ∈ d.H) {a : ↥d.G}
    (ha : w * d.diag x * w⁻¹ = a * d.diag x) {y : ↥d.G} (hy : y ∈ S ∩ (d.H : Set ↥d.G)) :
    a⁻¹ * (w * y * w⁻¹) ∈ S ∩ (d.H : Set ↥d.G) := by
  refine ⟨h w hw a ha y hy.1, ?_⟩
  have haH : a ∈ d.H := by
    have e : a = w * d.diag x * w⁻¹ * (d.diag x)⁻¹ := by rw [ha]; group
    rw [e]
    exact d.H.mul_mem (d.H.mul_mem (d.H.mul_mem hwH (d.diag_mem_H x)) (d.H.inv_mem hwH))
      (d.H.inv_mem (d.diag_mem_H x))
  exact d.H.mul_mem (d.H.inv_mem haH) (d.H.mul_mem (d.H.mul_mem hwH hy.2) (d.H.inv_mem hwH))

/-- **`(A_{G,H}(F) · (Ω_x ∩ H(F)))^{H(F)} ⊆ Ω ∩ H(F)`** for `Ω = A_G(F) · Ω_x^{G(F)}`: the
inclusion of Beuzart-Plessis, Astérisque 418, p. 251, `Ω ∩ H(F) = (Ω_x ∩ H_x(F))^H`, that holds
for every `Ω_x`. -/
theorem conj_mul_mem_AG_mul_conjSat_inter_H {Ωx : Set ↥d.G} {h c y : ↥d.G} (hh : h ∈ d.H)
    (hc : c ∈ d.AGH) (hy : y ∈ Ωx ∩ (d.H : Set ↥d.G)) :
    h * (c * y) * h⁻¹ ∈ ((d.AG : Set ↥d.G) * d.conjSat Ωx) ∩ (d.H : Set ↥d.G) := by
  have e : h * (c * y) * h⁻¹ = c * (h * y * h⁻¹) := by
    rw [← mul_assoc h, (Subgroup.mem_center_iff.mp (d.AG_le_center (d.AGH_le_AG hc)) h)]
    group
  refine ⟨?_, ?_⟩
  · rw [e]; exact Set.mul_mem_mul (d.AGH_le_AG hc) ⟨h, y, hy.1, rfl⟩
  · have hcH : c ∈ d.H := by obtain ⟨c', rfl⟩ := hc; exact d.diag_mem_H _
    exact d.H.mul_mem (d.H.mul_mem hh (d.H.mul_mem hcH hy.2)) (d.H.inv_mem hh)

/-- **Diagonal stability passes from `Ω'` to `Ω_x`**: if `g' ∈ Ω'` implies
`diag'(g'_W) ∈ Ω'` (`g'_W` the `GSpin(W'_x)`-component), then `y ∈ Ω_x = centProdSet Ω' Ω''`
implies `diag(y_W) ∈ Ω_x`: for `y = ι(g') (t₁, incl t₂)`, `diag(y_W) = ι(diag'(g'_W)) diag(t₁)`
(`fixEmbed_diag_eq`). -/
theorem diag_fst_mem_centProdSet {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (hP : ∀ g' ∈ Ω', (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g') ∈ Ω')
    {y : ↥d.G} (hy : y ∈ d.centProdSet hx Ω' Ω'') : d.diag (d.fst y) ∈ d.centProdSet hx Ω' Ω'' := by
  obtain ⟨⟨g', t₁, t₂⟩, ⟨hg', ht₁, -⟩, rfl⟩ := hy
  refine ⟨((d.restrictFix x hx).diag ((d.restrictFix x hx).fst g'), (t₁, t₁)),
    ⟨hP g' hg', ht₁, ht₁⟩, ?_⟩
  rw [centProd_apply, centProd_apply, map_mul, map_mul, fst_pair, fixEmbed_diag_eq,
    fst_fixEmbed]
  rfl

/-- **The diagonal part of an element of `Ω`** (for `Ω = A_G(F) Ω_x^{G(F)}`; the form, on diagonal
parts, of Beuzart-Plessis's (11.1.2), Astérisque 418, p. 234, as used on p. 251): if `Ω_x` is
stable under `y ↦ diag(y_W)` and `W` is not a hyperbolic plane, then for every
`g ∈ A_G(F) Ω_x^{G(F)}` the element `diag(g_W)` is `H(F)`-conjugate to `c y` with
`c ∈ A_{G,H}(F)` and `y ∈ Ω_x ∩ H(F)`.  From `g = a k y k⁻¹` with `y ∈ Ω_x` (not assumed
diagonal) the `W`-component gives `g_W = a_W k_W y_W k_W⁻¹` with `a_W` scalar, so `diag(g_W)` is
the conjugate of `diag(a_W) diag(y_W)` by `diag(k_W) ∈ H(F)`, and the stability hypothesis `hP`
puts `diag(y_W)` in `Ω_x ∩ H(F)`.  For `GSpin` this replaces BP's argument through the closed
embedding `Γ(H) → Γ(G)` on these elements. -/
theorem diag_fst_mem_AG_mul_conjSat (hW : ¬ IsHypPlane d.QW) {Ωx : Set ↥d.G}
    (hP : ∀ y ∈ Ωx, d.diag (d.fst y) ∈ Ωx) {g₀ : ↥d.G}
    (hg₀ : g₀ ∈ (d.AG : Set ↥d.G) * d.conjSat Ωx) :
    ∃ h ∈ d.H, ∃ c ∈ d.AGH, ∃ y ∈ Ωx ∩ (d.H : Set ↥d.G),
      d.diag (d.fst g₀) = h * (c * y) * h⁻¹ := by
  obtain ⟨a, ⟨⟨u, v⟩, ⟨hu, -⟩, rfl⟩, _, ⟨g, y, hy, rfl⟩, e⟩ := hg₀
  have hu' : u ∈ (scalarGSpin d.QW).range := by
    unfold splitCentralGSpin at hu; rwa [ite_eq_right_of_eq_false _ _ (eq_false hW)] at hu
  obtain ⟨c, rfl⟩ := hu'
  have ew := congrArg d.fst e
  simp only [map_mul, map_inv, fst_pair] at ew
  refine ⟨d.diag (d.fst g), d.diag_mem_H _, d.diag (scalarGSpin d.QW c), ⟨c, rfl⟩,
    d.diag (d.fst y), ⟨hP y hy, d.diag_mem_H _⟩, ?_⟩
  have hz : ∀ k : ↥(GSpin d.QW), scalarGSpin d.QW c * k = k * scalarGSpin d.QW c :=
    fun k => (Subgroup.mem_center_iff.mp (scalarGSpin_mem_center d.QW c) k).symm
  have ew' : d.fst g₀ = scalarGSpin d.QW c * (d.fst g * d.fst y * (d.fst g)⁻¹) := ew.symm
  have e2 : scalarGSpin d.QW c * (d.fst g * d.fst y * (d.fst g)⁻¹) =
      d.fst g * (scalarGSpin d.QW c * d.fst y) * (d.fst g)⁻¹ := by
    rw [← mul_assoc (scalarGSpin d.QW c), ← mul_assoc (scalarGSpin d.QW c), hz]
    group
  rw [ew', e2, map_mul, map_mul, map_inv, map_mul]

/-- **Diagonal elements of `Ω ∩ H(F)`** (the case `n = 1` of the inclusion
`Ω ∩ H(F) ⊆ (A_{G,H}(F) (Ω_x ∩ H(F)))^{H(F)}`, Beuzart-Plessis, Astérisque 418, p. 251 "by
11.1.2", for `Ω = A_G(F) Ω_x^{G(F)}`): if `Ω_x` is stable under `y ↦ diag(y_W)` and `W` is not a
hyperbolic plane, every `diag w ∈ A_G(F) Ω_x^{G(F)}` is `H(F)`-conjugate to `c y` with
`c ∈ A_{G,H}(F)` and `y ∈ Ω_x ∩ H(F)` (`diag_fst_mem_AG_mul_conjSat`).  The general case is
`AG_mul_conjSat_inter_H_eq` (`TraceFormula/DiagNbhdHContract.lean`). -/
theorem diag_mem_AG_mul_conjSat (hW : ¬ IsHypPlane d.QW) {Ωx : Set ↥d.G}
    (hP : ∀ y ∈ Ωx, d.diag (d.fst y) ∈ Ωx) {w : ↥(GSpin d.QW)}
    (hw : d.diag w ∈ (d.AG : Set ↥d.G) * d.conjSat Ωx) :
    ∃ h ∈ d.H, ∃ c ∈ d.AGH, ∃ y ∈ Ωx ∩ (d.H : Set ↥d.G), d.diag w = h * (c * y) * h⁻¹ :=
  diag_fst_mem_AG_mul_conjSat hW hP hw

/-- **`Ω ∩ H(F) = (A_{G,H}(F) (Ω_x ∩ H(F)))^{H(F)}` in the codimension-one case** (`r = 0`;
Beuzart-Plessis, Astérisque 418, p. 251, "by 11.1.2", for `Ω = A_G(F) Ω_x^{G(F)}` with `A_G(F)`
for `GSpin`), when `W` is not a hyperbolic plane and `Ω_x` is stable under `y ↦ diag(y_W)`
(`exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain_diag` gives `Ω'` stable under
`g' ↦ diag'(g'_W)`, and `diag_fst_mem_centProdSet` transfers this to `Ω_x = centProdSet Ω' Ω''`):
`⊆` is `diag_mem_AG_mul_conjSat` (all elements of `H(F)` are diagonal,
`eq_diag_fst_of_r_eq_zero`), `⊇` is `conj_mul_mem_AG_mul_conjSat_inter_H`.  The equality for all
`r`, for `G`-good `Ω_x`, is `AG_mul_conjSat_inter_H_eq` (`TraceFormula/DiagNbhdHContract.lean`). -/
theorem AG_mul_conjSat_inter_H_eq_of_r_eq_zero (hr : d.r = 0) (hW : ¬ IsHypPlane d.QW)
    {Ωx : Set ↥d.G} (hP : ∀ y ∈ Ωx, d.diag (d.fst y) ∈ Ωx) :
    ((d.AG : Set ↥d.G) * d.conjSat Ωx) ∩ (d.H : Set ↥d.G) =
      {g | ∃ h ∈ d.H, ∃ c ∈ d.AGH, ∃ y ∈ Ωx ∩ (d.H : Set ↥d.G), g = h * (c * y) * h⁻¹} := by
  ext g
  constructor
  · rintro ⟨hg, hgH⟩
    rw [d.eq_diag_fst_of_r_eq_zero hr hgH] at hg ⊢
    exact diag_mem_AG_mul_conjSat hW hP hg
  · rintro ⟨h, hh, c, hc, y, hy, rfl⟩
    exact conj_mul_mem_AG_mul_conjSat_inter_H hh hc hy

variable (x) in
/-- The `W`-component of `h ∈ Z̃_G(diag x)` lies in the `±`-normalizer `N^±(x)` of `x`. -/
private theorem fst_mem_pmNormalizer {h : ↥d.G} (hh : h ∈ d.centralizerModAG (d.diag x)) :
    d.fst h ∈ d.pmNormalizer x := by
  obtain ⟨ε₁, ε₂, h₁, -, hε⟩ := d.exists_sign_of_mem_centralizerModAG_diag hh
  have hf : d.fst h * x * (d.fst h)⁻¹ = scalarGSpin d.QW ε₁ * x := by
    have := congrArg d.fst hε
    simp only [map_mul, map_inv] at this
    exact this
  rcases h₁ with rfl | rfl
  · left; rw [hf, map_one, one_mul]
  · right; rw [hf]; exact (scalarGSpin_commute d.QW (-1) x).eq

variable (x) in
/-- `h ↦ [h_W]` from `Z̃_G(diag x) ∩ H(F)` to `C_x = N^±(x)/Z(x)`. -/
private def toPmQuot : ↥(d.centralizerModAG (d.diag x) ⊓ d.H) →* d.pmQuot x :=
  (QuotientGroup.mk' _).comp
    { toFun := fun h => ⟨d.fst (h : ↥d.G), fst_mem_pmNormalizer x h.2.1⟩
      map_one' := Subtype.ext (map_one d.fst)
      map_mul' := fun a b => Subtype.ext (map_mul d.fst (a : ↥d.G) b) }

/-- **`[Z̃_H(diag x) : H_x] = |C_x|`**: the index of `Z_G(diag x)(F) ∩ H(F)` in
`Z̃_G(diag x) ∩ H(F)` (the elements of `H(F)` centralizing `diag x` modulo `A_G(F)`) is the order of
`C_x = N^±(x)/Z(x)` (`pmQuot`).  Centralizing modulo `A_G(F)` inside `H(F)` is the same as
modulo `A_{G,H}(F)`, since `A_G ∩ H = A_{G,H}` (`AG_inf_H`).  For semisimple `x` this is the
index `[Z_{H̄}(x̄)(F) : H̄_{x̄}(F)]` of Beuzart-Plessis's (3.2.5) (Astérisque 418, p. 63) at the
group `H̄ = H/A_{G,H}` (non-reductive, p. 66 Remark), where for `U(W)` (BP p. 251) it is `1`; the
index equality below holds for all `x`.  The map is `h ↦ [h_W]`: its kernel is
`H_x` (the sign of `h` is diagonal, `sign_eq_of_mem_H`, so `h_W ∈ Z(x)` forces
`h (diag x) h⁻¹ = diag x`), and it is onto (`diag g` for `g ∈ N^±(x)`). -/
theorem index_centralizer_inf_H (x : ↥(GSpin d.QW)) :
    ((Subgroup.centralizer {d.diag x} ⊓ d.H).subgroupOf
      (d.centralizerModAG (d.diag x) ⊓ d.H)).index = Nat.card (d.pmQuot x) := by
  have hker : (toPmQuot x).ker = (Subgroup.centralizer {d.diag x} ⊓ d.H).subgroupOf
      (d.centralizerModAG (d.diag x) ⊓ d.H) := by
    ext ⟨h, hZ, hH⟩
    rw [MonoidHom.mem_ker, toPmQuot, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf,
      Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
      Subgroup.mem_centralizer_singleton_iff]
    change d.fst h * x = x * d.fst h ↔ h * d.diag x = d.diag x * h ∧ h ∈ d.H
    constructor
    · intro hc
      refine ⟨?_, hH⟩
      obtain ⟨ε₁, ε₂, -, -, hε⟩ := d.exists_sign_of_mem_centralizerModAG_diag hZ
      have hf : d.fst h * x * (d.fst h)⁻¹ = scalarGSpin d.QW ε₁ * x := by
        have := congrArg d.fst hε
        simp only [map_mul, map_inv] at this
        exact this
      rw [hc, mul_inv_cancel_right] at hf
      have h1 : ε₁ = 1 := scalarGSpin_injective d.QW (by
        rw [map_one]; exact (mul_eq_right.mp hf.symm))
      have h2 : ε₂ = 1 := (sign_eq_of_mem_H x hH hε).symm.trans h1
      rw [h1, h2] at hε
      have hs : d.scalarPair 1 1 = 1 := by
        rw [scalarPair, map_one, map_one]; exact map_one d.pair
      rw [hs, one_mul] at hε
      calc h * d.diag x = h * d.diag x * h⁻¹ * h := by group
        _ = d.diag x * h := by rw [hε]
    · rintro ⟨hc, -⟩
      have := congrArg d.fst hc
      simp only [map_mul] at this
      exact this
  have hsurj : Function.Surjective (toPmQuot x) := by
    intro q
    induction q using QuotientGroup.induction_on with | H g => ?_
    have hgZ : d.diag (g : ↥(GSpin d.QW)) ∈ d.centralizerModAG (d.diag x) := by
      rw [mem_centralizerModAG_iff]
      rcases g.2 with hg | hg
      · exact ⟨1, d.AG.one_mem, by rw [← map_inv, ← map_mul, ← map_mul, hg, one_mul]⟩
      · refine ⟨d.scalarPair (-1) (-1), d.scalarPair_mem_AG _ _, ?_⟩
        rw [← map_inv, ← map_mul, ← map_mul, hg, map_mul,
          (Subgroup.mem_center_iff.mp (d.AG_le_center (d.scalarPair_mem_AG (-1) (-1))) _).symm]
        congr 1
    exact ⟨⟨_, hgZ, d.diag_mem_H _⟩, rfl⟩
  rw [← hker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj]
  exact Nat.card_congr (Equiv.Set.univ _)

end Inter

end GGPData

end GSpinGGP
