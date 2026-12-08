/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.FixCentralSummand
import GSpinGGP.Literature.HarishChandra
import GSpinGGP.TraceFormula.GermHomogeneous

/-!
# Germs of `θ` at `fixEmbed(diag' y') · diag u` and of the descended function at `diag' y'`

Let `x ∈ GSpin(W)(F)` be semisimple with `W'_x` nondegenerate, `d' = d.restrictFix x hx`,
`y' ∈ GSpin(W'_x)`, `u ∈ T_x ∩ Γ(G,H)` with `W'_u = W'_x`, `ĝ = fixEmbed(diag' y') · diag u`
(`= diag(μ(y') u)`, `fixEmbed_diag`) with `G_ĝ ⊆ G_x`, and `θ` a quasi-character of `G(F)`.
For an open `ω' ∋ diag' y'` of `G'_x(F)`, put `θ'_u = 1_{ω'} · θ(fixEmbed(·) · diag u)`.

* `eventually_mem_of_isOpen_mul_expA`: `x e^Z ∈ ω` for `Z` near `0` when `ω ∋ x` is open.
* `nilScale_congr`, `nilScale_two_pow_eq`: multiplication by `2^k`, `k = dim W − dim W'_x` even,
  fixes every nilpotent orbit of `𝔤'_{h'}` (`nilScale_sq_eq`).
* `jHat_eq_jHat_of_centralizerIso_fixAmb`: the first identity of `jHat_eq_jHat_fixAmb` at `Z = 0`
  without the scaling, for a given `CentralizerIso` inverting `Φ`.
* `mem_of_isNilpotent_of_central_sup`, `mem_map_of_isNilpotent_fixEmbed_mul`: for any semisimple
  `h' ∈ G'_x(F)` and `ĝ = fixEmbed(h') · diag u`, every nilpotent element of `𝔤_ĝ` lies in
  `Φ(𝔤'_{h'})` (`𝔤_ĝ` is `Φ(𝔤'_{h'})` plus a central summand orthogonal to it for the trace form).
* `exists_nilOrbitEquiv_fixEmbed_mul`, `hasGermExpansion_fixEmbed_mul`: the two statements below
  at any semisimple `h'` in place of `diag' y'`.
* `exists_nilOrbitEquiv_fixEmbed_diag`: a bijection `E : Nil(𝔤_ĝ) ≃ Nil(𝔤'_{y'})` preserving
  regular orbits, sending the orbit of `Φ(Y)` to that of `Y`, with
  `ĵ_{𝔤_ĝ, b}(O, Φ Y') = ĵ_{𝔤'_{y'}, b'}(E O, Y')` (`jHat_eq_jHat_fixAmb` at `Z = 0`).
* `hasGermExpansion_fixEmbed_diag`: a local expansion of `θ` at `ĝ` gives one of `θ'_u` at
  `diag' y'` with the coefficients carried by `E`.
* `germ_fixEmbed_mul_diag`: `c ∘ E⁻¹` is a local expansion of `θ'_u` at `diag' y'` and
  `c_{θ'_u, E O}(diag' y') = c_{θ, O}(ĝ)`.
* `germ_orbitChoice_fixMap_mul`: for `y' ∈ Γ(G'_x, H'_x)`, the germ of `θ` at
  `diag(μ(y') u)` and `orbitChoice d (μ(y') u)` equals the germ of `θ'_u` at `diag' y'` and
  `orbitChoice d' y'`.
* `gammaIntegrand_fixMap_mul`: the integrand of `m_{geom,s}` at `μ(y') u` is
  `D^G(u)^{1/2} Δ(u)^{s−1/2}` times the integrand for `d'` and `θ'_u` at `y'`.
-/

open CliffordAlgebra Filter Topology

namespace GSpinGGP

section OpenNbhd

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type*} [NontriviallyNormedField F] [PAdicField F]
  {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]

/-- **`x e^Z ∈ ω` for `Z` near `0`** when `ω ∋ x` is open in `G(F) ⊆ A^×`: the topology of `A^×`
is induced by `a ↦ (a, a⁻¹)`, and `x e^Z → x`, `e^{-Z} x⁻¹ → x⁻¹`. -/
theorem eventually_mem_of_isOpen_mul_expA {G : Subgroup Aˣ} {ω : Set ↥G} (hω : IsOpen ω)
    {x : ↥G} (hx : x ∈ ω) :
    ∀ᶠ Z in 𝓝 (0 : A), ∀ y : ↥G, ((y : Aˣ) : A) = ((x : Aˣ) : A) * expA F Z → y ∈ ω := by
  let _ := isTopologicalRing_of_moduleTopology F A
  have hind : Topology.IsInducing (fun a : ↥G => (a : Aˣ)) := Topology.IsInducing.subtypeVal
  obtain ⟨V, hVo, hV⟩ := hind.isOpen_iff.mp hω
  have hxV : (x : Aˣ) ∈ V := by
    have : x ∈ (fun a : ↥G => (a : Aˣ)) ⁻¹' V := by rw [hV]; exact hx
    exact this
  have hVn : V ∈ 𝓝 (x : Aˣ) := hVo.mem_nhds hxV
  rw [Units.isEmbedding_embedProduct.isInducing.nhds_eq_comap] at hVn
  obtain ⟨T, hT, hTV⟩ := Filter.mem_comap.mp hVn
  have hc : Tendsto (fun Z : A => (((x : Aˣ) : A) * expA F Z,
      MulOpposite.op (expA F (-Z) * (((x : Aˣ)⁻¹ : Aˣ) : A))))
      (𝓝 0) (𝓝 (Units.embedProduct A (x : Aˣ))) := by
    have he := continuousAt_expA_at_zero F (A := A)
    have hzn : Tendsto (fun Z : A => -Z) (𝓝 0) (𝓝 0) := by
      have := (continuous_neg (G := A)).tendsto 0
      rwa [neg_zero] at this
    have h1 := he.tendsto
    have h2 := he.tendsto.comp hzn
    rw [expA_zero_eq_one] at h1 h2
    have h1' := ((continuous_const_mul ((x : Aˣ) : A)).tendsto 1).comp h1
    have h2' := ((continuous_mul_const (((x : Aˣ)⁻¹ : Aˣ) : A)).tendsto 1).comp h2
    simp only [mul_one, one_mul] at h1' h2'
    simp only [Units.embedProduct_apply]
    exact h1'.prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp h2')
  obtain ⟨U, hU, hinv⟩ := expA_mul_expA_neg F (A := A)
  filter_upwards [hc hT, hU] with Z hZT hZU y hy
  have hyi : (((y : Aˣ)⁻¹ : Aˣ) : A) = expA F (-Z) * (((x : Aˣ)⁻¹ : Aˣ) : A) := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hy, mul_assoc, ← mul_assoc (expA F Z), hinv Z hZU, one_mul, Units.mul_inv]
  have hmem : (y : Aˣ) ∈ V := by
    apply hTV
    simp only [Set.mem_preimage, Units.embedProduct_apply]
    rw [hy, hyi]
    exact hZT
  have : y ∈ (fun a : ↥G => (a : Aˣ)) ⁻¹' V := hmem
  rw [hV] at this
  exact this

omit [PAdicField F] [Module.Finite F A] [IsModuleTopology F A] in
/-- `nilScale c` depends only on `c`. -/
theorem nilScale_congr {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A} {c c' : A} (h : c = c')
    (hc : ∀ a : A, c * a = a * c) (hc𝔤 : ∀ Y ∈ 𝔤, c * Y ∈ 𝔤)
    (hc' : ∀ a : A, c' * a = a * c') (hc𝔤' : ∀ Y ∈ 𝔤, c' * Y ∈ 𝔤) (O : NilOrbit G 𝔤) :
    nilScale c hc hc𝔤 O = nilScale c' hc' hc𝔤' O := by
  subst h
  rfl

end OpenNbhd

/-! ## Nilpotent elements of a centralizer with a central summand -/

section CentralSup

variable {F : Type*} [Field F] {A : Type*} [Ring A] [Algebra F A]

/-- **Nilpotent elements avoid a central orthogonal summand**: let `b` be a symmetric form on `A`
with `b(X, N) = 0` whenever `X` commutes with the nilpotent element `N` (true for a trace form),
and let `𝔥 = 𝔷 ⊕ 𝔪` with `𝔷` commuting with `𝔥`, `b(𝔷, 𝔪) = 0` and `b` nondegenerate on `𝔥`.
Then every nilpotent `N ∈ 𝔥` lies in `𝔪`: writing `N = Z + M`, `b(Z, Z') = b(Z', N) = 0` for
`Z' ∈ 𝔷` and `b(Z, 𝔪) = 0`, so `Z = 0`. -/
theorem mem_of_isNilpotent_of_central_sup {b : LinearMap.BilinForm F A}
    (hb : ∀ X Y : A, b X Y = b Y X)
    (hnil : ∀ X Y : A, Commute X Y → IsNilpotent Y → b X Y = 0)
    {𝔥 𝔷 𝔪 : Submodule F A} (hsum : 𝔥 = 𝔷 ⊔ 𝔪) (hcen : ∀ Z ∈ 𝔷, ∀ a ∈ 𝔥, Commute Z a)
    (horth : ∀ Z ∈ 𝔷, ∀ Y ∈ 𝔪, b Z Y = 0)
    (hnd : ∀ Z ∈ 𝔥, (∀ X ∈ 𝔥, b Z X = 0) → Z = 0)
    {N : A} (hN : N ∈ 𝔥) (hn : IsNilpotent N) : N ∈ 𝔪 := by
  have hN' := hN
  rw [hsum] at hN'
  obtain ⟨Z, hZ, M, hM, rfl⟩ := Submodule.mem_sup.mp hN'
  have hZ𝔥 : Z ∈ 𝔥 := hsum ▸ Submodule.mem_sup_left hZ
  have hZ0 : Z = 0 := by
    refine hnd Z hZ𝔥 fun X hX => ?_
    rw [hsum] at hX
    obtain ⟨Z', hZ', M', hM', rfl⟩ := Submodule.mem_sup.mp hX
    have h1 : b Z' (Z + M) = 0 := hnil _ _ (hcen Z' hZ' _ hN) hn
    rw [map_add, horth Z' hZ' M hM, add_zero] at h1
    rw [map_add, horth Z hZ M' hM', add_zero, hb, h1]
  rw [hZ0, zero_add]
  exact hM

end CentralSup

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

local notation "d'" => d.restrictFix x hx

set_option quotPrecheck false in
local notation "Φ" =>
  (CliffordAlgebra.map (GGPData.fixIsoW _ x)).prodMap (CliffordAlgebra.map (GGPData.fixIsoV _ hx))

/-- **`2^k O = O`** for every nilpotent orbit `O` of `𝔤'_{h'}`, `h'` semisimple, as
`k = dim W − dim W'_x` is even (`even_m_sub_fixDim`, `nilScale_sq_eq`). -/
theorem nilScale_two_pow_eq (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (h' : ↥(d').G) (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient))
    (O : NilOrbit (grpCentralizer (d').G ((h' : ↥(d').G) : (d').ambientˣ))
      (lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)))
    (hc : ∀ a : (d').ambient, algebraMap F (d').ambient ((2 : F) ^ (d.m - d.fixDim x)) * a =
      a * algebraMap F (d').ambient ((2 : F) ^ (d.m - d.fixDim x)))
    (hc𝔤 : ∀ Y ∈ lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient),
      algebraMap F (d').ambient ((2 : F) ^ (d.m - d.fixDim x)) * Y ∈
        lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) :
    nilScale (algebraMap F (d').ambient ((2 : F) ^ (d.m - d.fixDim x))) hc hc𝔤 O = O := by
  obtain ⟨k, hk⟩ := d.even_m_sub_fixDim hxss
  have e : (2 : F) ^ (d.m - d.fixDim x) = ((2 : F) ^ k) ^ 2 := by
    rw [hk, ← pow_mul, mul_two]
  rw [nilScale_congr (congrArg (algebraMap F (d').ambient) e) hc hc𝔤 (Algebra.commutes _)
    (fun Y hY => by rw [← Algebra.smul_def]; exact LieSubalgebra.smul_mem _ _ hY)]
  exact nilScale_sq_eq (d') h' hss (pow_ne_zero _ two_ne_zero) O _

set_option maxHeartbeats 400000 in
-- the statement unifies several large centralizer types of the two ambient algebras
/-- `jHat_eq_jHat_nilScale_of_centralizerIso_fixAmb` at `Z = 0`, with `2^k E O' = E O'`
(`nilScale_two_pow_eq`): `ĵ_{𝔥, b}(O, Φ Y') = ĵ_{𝔤'_{h'}, b'}(E O', Y')`. -/
theorem jHat_eq_jHat_of_centralizerIso_fixAmb (ψ : NontrivialAddChar F)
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
    {Y' : (d').ambient}
    (hY' : Y' ∈ lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient))
    (hreg' : IsRegularSS (lieCentralizer (d').lie
      (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) Y')
    (hreg : IsRegularSS (lieCentralizer d.lie
      (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)) (Φ Y')) :
    jHat _ _ d.bilin ψ O (Φ Y') =
      jHat (grpCentralizer (d').G ((h' : ↥(d').G) : (d').ambientˣ))
        (lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) (d').bilin ψ
        (((nilOrbitCongr hG1 h𝔪1).symm.trans (ι.nilOrbitEquiv hG𝔪)) O') Y' := by
  have h0 : (0 : d.ambient) ∈ (lieCentralizer d.lie
      (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)).toSubmodule ⊓
      d.bilin.orthogonal ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)).map (Φ).toLieHom).toSubmodule := Submodule.zero_mem _
  have := d.jHat_eq_jHat_nilScale_of_centralizerIso_fixAmb hx ψ hxss h' hu hfu huΓ hcent hss
    ι hι hG𝔪 hG1 h𝔪1 hOO' h0 hY' hreg' (by rw [zero_add]; exact hreg)
  rw [zero_add] at this
  rw [this, d.nilScale_two_pow_eq hx hxss h' hss]

/-- **The trace form kills commuting nilpotents**: `b(X, N) = tr(L_{XN}) = 0` when `X` commutes
with the nilpotent element `N` (`XN` is nilpotent). -/
theorem bilin_eq_zero_of_commute_of_isNilpotent {X N : d.ambient}
    (h : Commute X N) (hN : IsNilpotent N) : d.bilin X N = 0 := by
  rw [bilin_apply]
  have h1 : IsNilpotent (X * N) := h.isNilpotent_mul_left hN
  have h2 : IsNilpotent (LinearMap.mulLeft F (X * N)) := h1.map (Algebra.lmul F d.ambient)
  exact (LinearMap.isNilpotent_trace_of_isNilpotent h2).eq_zero

/-- **Nilpotent elements of `𝔤_ĝ` lie in `Φ(𝔤'_{h'})`** at `ĝ = ι(h') diag u` for any semisimple
`h' ∈ G'_x(F)` and `u ∈ Γ(G,H) ∩ T_x` with `W'_u = W'_x` and `G_ĝ ⊆ G_x`: `𝔤_ĝ = 𝔷 ⊕ Φ(𝔤'_{h'})`
with `𝔷` central and orthogonal to `Φ(𝔤'_{h'})` (`centralSummand_fixAmb`), the trace form is
nondegenerate on `𝔤_ĝ` (`ĝ` is semisimple, `isSS_fixEmbed_mul`) and kills commuting nilpotents
(`bilin_eq_zero_of_commute_of_isNilpotent`), so `mem_of_isNilpotent_of_central_sup` applies.
(`mem_map_of_isNilpotent_fixAmb` is the case `h' = diag' y'` with `μ(y') u ∈ Γ(G,H)`.) -/
theorem mem_map_of_isNilpotent_fixEmbed_mul (h' : ↥(d').G) {u : ↥(GSpin d.QW)}
    (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x) (huΓ : d.IsGammaElt u)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) {N : d.ambient}
    (hN : N ∈ lieCentralizer d.lie
      (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient))
    (hn : IsNilpotent N) :
    N ∈ (lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
      (d').ambient)).map (Φ).toLieHom := by
  obtain ⟨hsum, -, hcen, -, horth, -⟩ := d.centralSummand_fixAmb hx h' hu hfu huΓ hcent hss
  have hnd := restrictForm_lieCentralizer_nondegenerate d _
    (d.isSS_fixEmbed_mul hx h' hfu huΓ hss)
  refine mem_of_isNilpotent_of_central_sup (ggp_bilin_symm d)
    (fun X Y h hY => d.bilin_eq_zero_of_commute_of_isNilpotent h hY) hsum hcen horth
    (fun Z hZ h => congrArg Subtype.val (hnd.1 ⟨Z, hZ⟩ fun X => h X X.property)) hN hn

/-- **The orbit bijection at `ĝ = ι(h') diag u`, `h'` semisimple**: there is
`E : Nil(G_ĝ, 𝔤_ĝ) ≃ Nil(G'_{h'}, 𝔤'_{h'})` preserving regular orbits, sending the orbit of `Φ(Y)`
to that of `Y`, with `ĵ_{𝔤_ĝ, b}(O, Φ Y') = ĵ_{𝔤'_{h'}, b'}(E O, Y')` for `Y'` regular
semisimple. `E` is `Nil(𝔤_ĝ) ≃ Nil(Φ(𝔤'_{h'}))` (`exists_nilOrbitEquiv_of_le`, nilpotent elements
of `𝔤_ĝ` lie in `Φ(𝔤'_{h'})` by `mem_map_of_isNilpotent_fixEmbed_mul`) followed by the
`CentralizerIso` of `exists_centralizerIso_fixAmb`; the identity is the first one of
`jHat_eq_jHat_fixAmb` at `Z = 0`, with `2^k E O = E O`. -/
theorem exists_nilOrbitEquiv_fixEmbed_mul (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (h' : ↥(d').G) {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    (hfu : fixedSub u = fixedSub x) (huΓ : d.IsGammaElt u)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) =
      (d.fixEmbed hx h' * d.diag u) * g → g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) :
    ∃ E : NilOrbit (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) :
        d.ambientˣ)) (lieCentralizer d.lie (((d.fixEmbed hx h' * d.diag u : ↥d.G) :
        d.ambientˣ) : d.ambient)) ≃ NilOrbit (grpCentralizer (d').G ((h' : ↥(d').G) :
        (d').ambientˣ)) (lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)),
      (∀ O, E O ∈ NilReg (grpCentralizer (d').G ((h' : ↥(d').G) : (d').ambientˣ))
          (lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) ↔
          O ∈ NilReg (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) :
          d.ambientˣ)) (lieCentralizer d.lie (((d.fixEmbed hx h' * d.diag u : ↥d.G) :
          d.ambientˣ) : d.ambient))) ∧
      (∀ O (Y : (d').ambient), Y ∈ (lieCentralizer (d').lie (((h' : ↥(d').G) :
          (d').ambientˣ) : (d').ambient)) →
        Φ Y ∈ (Subtype.val '' nilOrbitSet O : Set d.ambient) →
        Y ∈ (Subtype.val '' nilOrbitSet (E O) : Set (d').ambient)) ∧
      ∀ O {Y' : (d').ambient}, Y' ∈ (lieCentralizer (d').lie (((h' : ↥(d').G) :
          (d').ambientˣ) : (d').ambient)) → IsRegularSS (lieCentralizer (d').lie (((h' :
          ↥(d').G) : (d').ambientˣ) : (d').ambient)) Y' →
        jHat (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
            (lieCentralizer d.lie (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ)
            : d.ambient)) d.bilin ψ O (Φ Y') = jHat (grpCentralizer (d').G ((h' :
            ↥(d').G) : (d').ambientˣ)) (lieCentralizer (d').lie (((h' : ↥(d').G) :
            (d').ambientˣ) : (d').ambient)) (d').bilin ψ (E O) Y' := by
  have hG𝔪 := fun g hg Y hY => d.conj_mem_map_lieCentralizer_fixAmb hx hxss h' hfu hcent
    (g := g) (Y := Y) hg hY
  have hιex := d.exists_centralizerIso_fixAmb hx hxss h' hfu huΓ hcent
  obtain ⟨ι, hι⟩ := hιex
  have hG1 := grpCentralizer_one (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u :
      ↥d.G) : d.ambientˣ))
  have h𝔪1 : lieCentralizer ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
      (d').ambient)).map (Φ).toLieHom) ((1 : d.ambientˣ) : d.ambient) = ((lieCentralizer (d').lie
      (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)).map (Φ).toLieHom) := by
    ext X; exact mem_lieCentralizer_units_one
  have hle : ((lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
      (d').ambient)).map (Φ).toLieHom) ≤ (lieCentralizer d.lie (((d.fixEmbed hx h' *
      d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)) := fun m hm => by
    obtain ⟨Y, hY, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hm
    exact d.map_mem_lieCentralizer_fixEmbed_mul hx h' hfu hY
  obtain ⟨E₀, hE₀⟩ := exists_nilOrbitEquiv_of_le (G := (grpCentralizer d.G ((d.fixEmbed hx
      h' * d.diag u : ↥d.G) : d.ambientˣ))) hle
    (fun N hN hn => d.mem_map_of_isNilpotent_fixEmbed_mul hx h' hu hfu huΓ hcent hss hN hn)
  have hcs := d.centralSummand_fixAmb hx h' hu hfu huΓ hcent hss
  obtain ⟨hsum, hdisj, hcen, -, -, -⟩ := hcs
  have hGd : ∀ g ∈ d.G, ∀ Y ∈ d.lie, (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈ d.lie :=
    d.conj_mem_lie_of_mem
  have hG𝔥 : ∀ g ∈ (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) :
      d.ambientˣ)), ∀ Y ∈ (lieCentralizer d.lie (((d.fixEmbed hx h' * d.diag u : ↥d.G)
      : d.ambientˣ) : d.ambient)), (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈ (lieCentralizer d.lie
      (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)) :=
    fun _ hg _ hY => conj_mem_lieCentralizer hGd hg hY
  have hGd' : ∀ g ∈ (d').G, ∀ Y ∈ (d').lie, (g : (d').ambient) * Y * (↑g⁻¹ : (d').ambient) ∈
      (d').lie := (d').conj_mem_lie_of_mem
  have hE₀' : ∀ O, (Subtype.val '' nilOrbitSet (E₀.symm O) : Set d.ambient) =
      Subtype.val '' nilOrbitSet O := fun O => by
    have := hE₀ (E₀.symm O)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  refine ⟨E₀.symm.trans ((nilOrbitCongr hG1 h𝔪1).symm.trans (ι.nilOrbitEquiv hG𝔪)),
    fun O => ?_, fun O Y hY hYO => ?_, fun O Y' hY' hreg' => ?_⟩
  · have h1 := ι.nilOrbitEquiv_mem_nilReg_iff hG𝔪 hGd' ((nilOrbitCongr hG1 h𝔪1).symm (E₀.symm O))
    have h2 := nilOrbitCongr_mem_nilReg_iff hG1 h𝔪1 ((nilOrbitCongr hG1 h𝔪1).symm (E₀.symm O))
    rw [Equiv.apply_symm_apply] at h2
    have h3 := nilOrbitEquiv_mem_nilReg_iff_in hsum hdisj hcen hG𝔪 hG𝔥 E₀ hE₀ (E₀.symm O)
    rw [Equiv.apply_symm_apply] at h3
    exact h1.trans (h2.symm.trans h3.symm)
  · have L := d.mem_nilOrbitSet_centralizerIso_fixAmb hx (h' := h') (u := u)
    exact L ι hι hG𝔪 hG1 h𝔪1 (E₀.symm O) Y hY (by rw [hE₀']; exact hYO)
  · have L := d.jHat_eq_jHat_of_centralizerIso_fixAmb hx ψ hxss h' hu hfu huΓ hcent hss
    have hr := d.isRegularSS_lieCentralizer_fixAmb hx h' (u := u)
    exact L ι hι hG𝔪 hG1 h𝔪1 (hE₀' O).symm hY' hreg' (hr hu hfu huΓ hcent hreg')

/-- **Transport of a local expansion at a semisimple `h' ∈ ω'`**: if
`θ(ĝ e^X) = ∑_O c(O) ĵ(O, X)` near `0`, `ĝ = ι(h') diag u`, then
`θ'_u(h' e^{Y'}) = ∑_{O'} c(E⁻¹ O') ĵ(O', Y')` near `0`, for any bijection `E` carrying
`ĵ(O, Φ ·)` to `ĵ(E O, ·)` on regular elements. Here `θ'_u(h' e^{Y'}) = θ(ĝ e^{Φ Y'})` for `Y'`
near `0` (`fixEmbed = Φ` on `G'_x(F)`, `Φ(e^{Y'}) = e^{Φ Y'}`, `diag u` commutes with the image of
`Φ`, and `h' e^{Y'} ∈ ω'`). -/
theorem hasGermExpansion_fixEmbed_mul (ψ : NontrivialAddChar F) {θ : ↥d.G → ℂ}
    (ω' : Set ↥(d').G) (hω' : IsOpen ω') (h' : ↥(d').G) (hh'ω : h' ∈ ω')
    {u : ↥(GSpin d.QW)} (hfu : fixedSub u = fixedSub x)
    (E : NilOrbit (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) :
        d.ambientˣ)) (lieCentralizer d.lie (((d.fixEmbed hx h' * d.diag u : ↥d.G) :
        d.ambientˣ) : d.ambient)) ≃ NilOrbit (grpCentralizer (d').G ((h' : ↥(d').G) :
        (d').ambientˣ)) (lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)))
    (hE : ∀ O {Y' : (d').ambient}, Y' ∈ (lieCentralizer (d').lie (((h' : ↥(d').G) :
        (d').ambientˣ) : (d').ambient)) → IsRegularSS (lieCentralizer (d').lie (((h' :
        ↥(d').G) : (d').ambientˣ) : (d').ambient)) Y' →
      jHat (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ))
          (lieCentralizer d.lie (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) :
          d.ambient)) d.bilin ψ O (Φ Y') = jHat (grpCentralizer (d').G ((h' : ↥(d').G) :
          (d').ambientˣ)) (lieCentralizer (d').lie (((h' : ↥(d').G) : (d').ambientˣ) :
          (d').ambient)) (d').bilin ψ (E O) Y')
    (hreg : ∀ {Y' : (d').ambient}, IsRegularSS (lieCentralizer (d').lie (((h' : ↥(d').G)
        : (d').ambientˣ) : (d').ambient)) Y' → IsRegularSS (lieCentralizer d.lie (((d.fixEmbed hx
        h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)) (Φ Y'))
    {c : NilOrbit (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag u : ↥d.G) :
        d.ambientˣ)) (lieCentralizer d.lie (((d.fixEmbed hx h' * d.diag u : ↥d.G) :
        d.ambientˣ) : d.ambient)) → ℂ}
    (hc : HasGermExpansion d.G d.lie d.bilin ψ θ (d.fixEmbed hx h' * d.diag u) c) :
    HasGermExpansion (d').G (d').lie (d').bilin ψ
      (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag u)) h' (c ∘ E.symm) := by
  obtain ⟨hcfin, ω₂, hω₂, hc⟩ := hc
  have hinj := d.fixAmb_injective hx
  obtain ⟨r, hr⟩ := (Φ).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  have hrΦ : ∀ Y, r (Φ Y) = Y := fun Y => LinearMap.congr_fun hr Y
  have hexp : ∀ Z, Φ (expA F Z) = expA F (Φ Z) := fun Z =>
    map_expA_of_leftInverse (Φ).toLinearMap r (fun n => map_pow Φ _ n) (fun n => hrΦ _)
  have hΦc : Continuous (Φ) := IsModuleTopology.continuous_of_linearMap (Φ).toLinearMap
  have hω₂' : (Φ) ⁻¹' ω₂ ∈ 𝓝 (0 : (d').ambient) :=
    hΦc.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hω₂)
  have hω₃ := eventually_mem_of_isOpen_mul_expA (F := F) hω' hh'ω
  refine ⟨hcfin.preimage E.symm.injective.injOn, _, Filter.inter_mem hω₂' hω₃,
    fun Y' hY'ω hY' hY'r y hy => ?_⟩
  obtain ⟨hY'2, hY'3⟩ := hY'ω
  rw [Set.indicator_of_mem (hY'3 y hy)]
  have hcu : Commute (((d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) (expA F (Φ Y')) :=
    hexp Y' ▸ d.commute_fixAmb_of_fixedSub_le hx hfu.ge (expA F Y')
  have hz : (((d.fixEmbed hx y * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) =
      (((d.fixEmbed hx h' * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient) * expA F (Φ Y')
          := by
    rw [Subgroup.coe_mul, Units.val_mul, Subgroup.coe_mul, Units.val_mul]
    change Φ ((y : (d').ambientˣ) : (d').ambient) * _ =
      Φ (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient) * _ * _
    rw [hy, map_mul, hexp, mul_assoc, mul_assoc, hcu.eq]
  have hΦY : Φ Y' ∈ (lieCentralizer d.lie (((d.fixEmbed hx h' * d.diag u : ↥d.G) :
      d.ambientˣ) : d.ambient)) := d.map_mem_lieCentralizer_fixEmbed_mul hx _ hfu hY'
  rw [hc (Φ Y') hY'2 hΦY (hreg hY'r) _ hz, ← finsum_comp_equiv E]
  refine finsum_congr fun O => ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [hE O hY' hY'r]

set_option maxHeartbeats 400000 in
-- the statement unifies several large centralizer types of the two ambient algebras
/-- **The orbit bijection at `ĝ = fixEmbed(diag' y') · diag u`**: there is
`E : Nil(G_ĝ, 𝔤_ĝ) ≃ Nil(G'_{y'}, 𝔤'_{y'})` preserving regular orbits, sending the orbit of `Φ(Y)`
to that of `Y`, with `ĵ_{𝔤_ĝ, b}(O, Φ Y') = ĵ_{𝔤'_{y'}, b'}(E O, Y')` for `Y'` regular
semisimple. `E` is `Nil(𝔤_ĝ) ≃ Nil(Φ(𝔤'_{y'}))` (`exists_nilOrbitEquiv_of_le`, nilpotent elements
of `𝔤_ĝ` lie in `Φ(𝔤'_{y'})`) followed by the `CentralizerIso` of `exists_centralizerIso_fixAmb`;
the identity is the first one of `jHat_eq_jHat_fixAmb` at `Z = 0`, with `2^k E O = E O`. -/
theorem exists_nilOrbitEquiv_fixEmbed_diag (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (y' : ↥(GSpin (d').QW)) {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    (hfu : fixedSub u = fixedSub x) (huΓ : d.IsGammaElt u)
    (hyΓ : d.IsGammaElt (GSpin.map (d.fixIsoW x) (d').nondeg y' * u))
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx ((d').diag y') * d.diag u) =
      (d.fixEmbed hx ((d').diag y') * d.diag u) * g → g * d.diag x = d.diag x * g)
    (hss : IsSS F ((((d').diag y' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) :
    ∃ E : NilOrbit (grpCentralizer d.G ((d.fixEmbed hx ((d').diag y') * d.diag u : ↥d.G) :
        d.ambientˣ)) (lieCentralizer d.lie (((d.fixEmbed hx ((d').diag y') * d.diag u : ↥d.G) :
        d.ambientˣ) : d.ambient)) ≃ NilOrbit (grpCentralizer (d').G (((d').diag y' : ↥(d').G) :
        (d').ambientˣ)) (lieCentralizer (d').lie ((((d').diag y' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)),
      (∀ O, E O ∈ NilReg (grpCentralizer (d').G (((d').diag y' : ↥(d').G) : (d').ambientˣ))
          (lieCentralizer (d').lie ((((d').diag y' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) ↔
          O ∈ NilReg (grpCentralizer d.G ((d.fixEmbed hx ((d').diag y') * d.diag u : ↥d.G) :
          d.ambientˣ)) (lieCentralizer d.lie (((d.fixEmbed hx ((d').diag y') * d.diag u : ↥d.G) :
          d.ambientˣ) : d.ambient))) ∧
      (∀ O (Y : (d').ambient), Y ∈ (lieCentralizer (d').lie ((((d').diag y' : ↥(d').G) :
          (d').ambientˣ) : (d').ambient)) →
        Φ Y ∈ (Subtype.val '' nilOrbitSet O : Set d.ambient) →
        Y ∈ (Subtype.val '' nilOrbitSet (E O) : Set (d').ambient)) ∧
      ∀ O {Y' : (d').ambient}, Y' ∈ (lieCentralizer (d').lie ((((d').diag y' : ↥(d').G) :
          (d').ambientˣ) : (d').ambient)) → IsRegularSS (lieCentralizer (d').lie ((((d').diag y' :
          ↥(d').G) : (d').ambientˣ) : (d').ambient)) Y' →
        jHat (grpCentralizer d.G ((d.fixEmbed hx ((d').diag y') * d.diag u : ↥d.G) : d.ambientˣ))
            (lieCentralizer d.lie (((d.fixEmbed hx ((d').diag y') * d.diag u : ↥d.G) : d.ambientˣ)
            : d.ambient)) d.bilin ψ O (Φ Y') = jHat (grpCentralizer (d').G (((d').diag y' :
            ↥(d').G) : (d').ambientˣ)) (lieCentralizer (d').lie ((((d').diag y' : ↥(d').G) :
            (d').ambientˣ) : (d').ambient)) (d').bilin ψ (E O) Y' := by
  have hG𝔪 := fun g hg Y hY => d.conj_mem_map_lieCentralizer_fixAmb hx hxss ((d').diag y') hfu hcent
    (g := g) (Y := Y) hg hY
  obtain ⟨ι, hι⟩ := d.exists_centralizerIso_fixAmb hx hxss ((d').diag y') hfu huΓ hcent
  have hG1 := grpCentralizer_one (grpCentralizer d.G ((d.fixEmbed hx ((d').diag y') * d.diag u :
      ↥d.G) : d.ambientˣ))
  have h𝔪1 : lieCentralizer ((lieCentralizer (d').lie ((((d').diag y' : ↥(d').G) : (d').ambientˣ) :
      (d').ambient)).map (Φ).toLieHom) ((1 : d.ambientˣ) : d.ambient) = ((lieCentralizer (d').lie
      ((((d').diag y' : ↥(d').G) : (d').ambientˣ) : (d').ambient)).map (Φ).toLieHom) := by
    ext X; exact mem_lieCentralizer_units_one
  have hle : ((lieCentralizer (d').lie ((((d').diag y' : ↥(d').G) : (d').ambientˣ) :
      (d').ambient)).map (Φ).toLieHom) ≤ (lieCentralizer d.lie (((d.fixEmbed hx ((d').diag y') *
      d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)) := fun m hm => by
    obtain ⟨Y, hY, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hm
    exact d.map_mem_lieCentralizer_fixEmbed_mul hx ((d').diag y') hfu hY
  obtain ⟨E₀, hE₀⟩ := exists_nilOrbitEquiv_of_le (G := (grpCentralizer d.G ((d.fixEmbed hx
      ((d').diag y') * d.diag u : ↥d.G) : d.ambientˣ))) hle
    (fun N hN hn => d.mem_map_of_isNilpotent_fixAmb hx y' hu hfu hyΓ hN hn)
  obtain ⟨hsum, hdisj, hcen, -, -, -⟩ := d.centralSummand_fixAmb hx ((d').diag y') hu hfu huΓ hcent
      hss
  have hGd : ∀ g ∈ d.G, ∀ Y ∈ d.lie, (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈ d.lie :=
    d.conj_mem_lie_of_mem
  have hG𝔥 : ∀ g ∈ (grpCentralizer d.G ((d.fixEmbed hx ((d').diag y') * d.diag u : ↥d.G) :
      d.ambientˣ)), ∀ Y ∈ (lieCentralizer d.lie (((d.fixEmbed hx ((d').diag y') * d.diag u : ↥d.G)
      : d.ambientˣ) : d.ambient)), (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈ (lieCentralizer d.lie
      (((d.fixEmbed hx ((d').diag y') * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)) :=
    fun _ hg _ hY => conj_mem_lieCentralizer hGd hg hY
  have hGd' : ∀ g ∈ (d').G, ∀ Y ∈ (d').lie, (g : (d').ambient) * Y * (↑g⁻¹ : (d').ambient) ∈
      (d').lie := (d').conj_mem_lie_of_mem
  have hE₀' : ∀ O, (Subtype.val '' nilOrbitSet (E₀.symm O) : Set d.ambient) =
      Subtype.val '' nilOrbitSet O := fun O => by
    have := hE₀ (E₀.symm O)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  refine ⟨E₀.symm.trans ((nilOrbitCongr hG1 h𝔪1).symm.trans (ι.nilOrbitEquiv hG𝔪)),
    fun O => ?_, fun O Y hY hYO => ?_, fun O Y' hY' hreg' => ?_⟩
  · have h1 := ι.nilOrbitEquiv_mem_nilReg_iff hG𝔪 hGd' ((nilOrbitCongr hG1 h𝔪1).symm (E₀.symm O))
    have h2 := nilOrbitCongr_mem_nilReg_iff hG1 h𝔪1 ((nilOrbitCongr hG1 h𝔪1).symm (E₀.symm O))
    rw [Equiv.apply_symm_apply] at h2
    have h3 := nilOrbitEquiv_mem_nilReg_iff_in hsum hdisj hcen hG𝔪 hG𝔥 E₀ hE₀ (E₀.symm O)
    rw [Equiv.apply_symm_apply] at h3
    exact h1.trans (h2.symm.trans h3.symm)
  · exact d.mem_nilOrbitSet_centralizerIso_fixAmb hx ι hι hG𝔪 hG1 h𝔪1 (E₀.symm O) Y hY
      (by rw [hE₀']; exact hYO)
  · exact d.jHat_eq_jHat_of_centralizerIso_fixAmb hx ψ hxss ((d').diag y') hu hfu huΓ hcent hss
      ι hι hG𝔪 hG1 h𝔪1 (hE₀' O).symm hY' hreg'
      (d.isRegularSS_lieCentralizer_fixAmb hx ((d').diag y') hu hfu huΓ hcent hreg')

/-- **Transport of a local expansion**: if `θ(ĝ e^X) = ∑_O c(O) ĵ(O, X)` near `0`, then
`θ'_u(diag' y' · e^{Y'}) = ∑_{O'} c(E⁻¹ O') ĵ(O', Y')` near `0`, for any bijection `E` carrying
`ĵ(O, Φ ·)` to `ĵ(E O, ·)` on regular elements. Here `θ'_u(diag' y' · e^{Y'}) = θ(ĝ e^{Φ Y'})`
for `Y'` near `0` (`fixEmbed = Φ` on `G'_x(F)`, `Φ(e^{Y'}) = e^{Φ Y'}`, `diag u` commutes with the
image of `Φ`, and `diag' y' · e^{Y'} ∈ ω'`); the case `h' = diag' y'` of
`hasGermExpansion_fixEmbed_mul`. -/
theorem hasGermExpansion_fixEmbed_diag (ψ : NontrivialAddChar F) {θ : ↥d.G → ℂ}
    (ω' : Set ↥(d').G) (hω' : IsOpen ω') (y' : ↥(GSpin (d').QW)) (hy'ω : (d').diag y' ∈ ω')
    {u : ↥(GSpin d.QW)} (hfu : fixedSub u = fixedSub x)
    (E : NilOrbit (grpCentralizer d.G ((d.fixEmbed hx ((d').diag y') * d.diag u : ↥d.G) :
        d.ambientˣ)) (lieCentralizer d.lie (((d.fixEmbed hx ((d').diag y') * d.diag u : ↥d.G) :
        d.ambientˣ) : d.ambient)) ≃ NilOrbit (grpCentralizer (d').G (((d').diag y' : ↥(d').G) :
        (d').ambientˣ)) (lieCentralizer (d').lie ((((d').diag y' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)))
    (hE : ∀ O {Y' : (d').ambient}, Y' ∈ (lieCentralizer (d').lie ((((d').diag y' : ↥(d').G) :
        (d').ambientˣ) : (d').ambient)) → IsRegularSS (lieCentralizer (d').lie ((((d').diag y' :
        ↥(d').G) : (d').ambientˣ) : (d').ambient)) Y' →
      jHat (grpCentralizer d.G ((d.fixEmbed hx ((d').diag y') * d.diag u : ↥d.G) : d.ambientˣ))
          (lieCentralizer d.lie (((d.fixEmbed hx ((d').diag y') * d.diag u : ↥d.G) : d.ambientˣ) :
          d.ambient)) d.bilin ψ O (Φ Y') = jHat (grpCentralizer (d').G (((d').diag y' : ↥(d').G) :
          (d').ambientˣ)) (lieCentralizer (d').lie ((((d').diag y' : ↥(d').G) : (d').ambientˣ) :
          (d').ambient)) (d').bilin ψ (E O) Y')
    (hreg : ∀ {Y' : (d').ambient}, IsRegularSS (lieCentralizer (d').lie ((((d').diag y' : ↥(d').G)
        : (d').ambientˣ) : (d').ambient)) Y' → IsRegularSS (lieCentralizer d.lie (((d.fixEmbed hx
        ((d').diag y') * d.diag u : ↥d.G) : d.ambientˣ) : d.ambient)) (Φ Y'))
    {c : NilOrbit (grpCentralizer d.G ((d.fixEmbed hx ((d').diag y') * d.diag u : ↥d.G) :
        d.ambientˣ)) (lieCentralizer d.lie (((d.fixEmbed hx ((d').diag y') * d.diag u : ↥d.G) :
        d.ambientˣ) : d.ambient)) → ℂ}
    (hc : HasGermExpansion d.G d.lie d.bilin ψ θ (d.fixEmbed hx ((d').diag y') * d.diag u) c) :
    HasGermExpansion (d').G (d').lie (d').bilin ψ
      (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag u)) ((d').diag y') (c ∘ E.symm) :=
  d.hasGermExpansion_fixEmbed_mul hx ψ ω' hω' ((d').diag y') hy'ω hfu E hE hreg hc

set_option maxHeartbeats 400000 in
-- the statement unifies several large centralizer types of the two ambient algebras
/-- **Germs at `fixEmbed(diag' y') · diag u` and at `diag' y'`** (Thesis Prop 4.2.1, part 1(iv),
and Prop 12.1.1; Beuzart-Plessis, Astérisque 418, Prop 4.5.1(iv) and Prop 11.2.1). Let `θ` be a
quasi-character of `G(F)`, `ω' ∋ diag' y'` open in `G'_x(F)` and
`θ'_u = 1_{ω'} · θ(fixEmbed(·) · diag u)`. There is a bijection
`E : Nil(𝔤_ĝ) ≃ Nil(𝔤'_{y'})`, `ĝ = fixEmbed(diag' y') · diag u`, preserving regular orbits and
sending the orbit of `Φ(Y)` to that of `Y`, such that every local expansion `c` of `θ` at `ĝ`
gives the local expansion `c ∘ E⁻¹` of `θ'_u` at `diag' y'`, and
`c_{θ'_u, E O}(diag' y') = c_{θ, O}(ĝ)` for every `O`. Here `θ'_u` is `θ` restricted along
`g' ↦ Φ(g') · diag u` without the factor `(η_x^G)^{1/2}` of BP §4.4
(`η_x^G = D^G / D^{G_x}` near `x`), which is why no discriminant ratio appears; the factor
`D^G(·)^{1/2}` enters where the germ is used. Proof: the expansion of `θ` at `ĝ` restricted to
`Φ(𝔤'_{y'})` is an expansion of `θ'_u` at `diag' y'` (`hasGermExpansion_fixEmbed_diag`,
`exists_nilOrbitEquiv_fixEmbed_diag`), and germs are the coefficients of any expansion
(`germ_eq_of_hasGermExpansion` on both sides). -/
theorem germ_fixEmbed_mul_diag (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {θ : ↥d.G → ℂ} (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ)
    (ω' : Set ↥(d').G) (hω' : IsOpen ω') (y' : ↥(GSpin (d').QW)) (hy'ω : (d').diag y' ∈ ω')
    {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x)
    (huΓ : d.IsGammaElt u) (hyΓ : d.IsGammaElt (GSpin.map (d.fixIsoW x) (d').nondeg y' * u))
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx ((d').diag y') * d.diag u) =
      (d.fixEmbed hx ((d').diag y') * d.diag u) * g → g * d.diag x = d.diag x * g)
    (hss : IsSS F ((((d').diag y' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) :
    ∃ E : NilOrbit (grpCentralizer d.G ((d.fixEmbed hx ((d').diag y') * d.diag u : ↥d.G) :
        d.ambientˣ)) (lieCentralizer d.lie (((d.fixEmbed hx ((d').diag y') * d.diag u : ↥d.G) :
        d.ambientˣ) : d.ambient)) ≃ NilOrbit (grpCentralizer (d').G (((d').diag y' : ↥(d').G) :
        (d').ambientˣ)) (lieCentralizer (d').lie ((((d').diag y' : ↥(d').G) : (d').ambientˣ) :
        (d').ambient)),
      (∀ O, E O ∈ NilReg (grpCentralizer (d').G (((d').diag y' : ↥(d').G) : (d').ambientˣ))
          (lieCentralizer (d').lie ((((d').diag y' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) ↔
          O ∈ NilReg (grpCentralizer d.G ((d.fixEmbed hx ((d').diag y') * d.diag u : ↥d.G) :
          d.ambientˣ)) (lieCentralizer d.lie (((d.fixEmbed hx ((d').diag y') * d.diag u : ↥d.G) :
          d.ambientˣ) : d.ambient))) ∧
      (∀ O (Y : (d').ambient), Y ∈ (lieCentralizer (d').lie ((((d').diag y' : ↥(d').G) :
          (d').ambientˣ) : (d').ambient)) →
        Φ Y ∈ (Subtype.val '' nilOrbitSet O : Set d.ambient) →
        Y ∈ (Subtype.val '' nilOrbitSet (E O) : Set (d').ambient)) ∧
      (∀ c, HasGermExpansion d.G d.lie d.bilin ψ θ (d.fixEmbed hx ((d').diag y') * d.diag u) c →
        HasGermExpansion (d').G (d').lie (d').bilin ψ
          (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag u)) ((d').diag y') (c ∘ E.symm)) ∧
      ∀ O, germ (d').G (d').lie (d').bilin ψ
          (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag u)) ((d').diag y') (E O) =
        germ d.G d.lie d.bilin ψ θ (d.fixEmbed hx ((d').diag y') * d.diag u) O := by
  obtain ⟨E, hreg, hmem, hj⟩ :=
    d.exists_nilOrbitEquiv_fixEmbed_diag hx ψ hxss y' hu hfu huΓ hyΓ hcent hss
  have hexp : ∀ c, HasGermExpansion d.G d.lie d.bilin ψ θ
      (d.fixEmbed hx ((d').diag y') * d.diag u) c →
      HasGermExpansion (d').G (d').lie (d').bilin ψ
        (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag u)) ((d').diag y') (c ∘ E.symm) :=
    fun c hc => d.hasGermExpansion_fixEmbed_diag hx ψ ω' hω' y' hy'ω hfu E
      (fun O _ hY' hr => hj O hY' hr)
      (fun hr => d.isRegularSS_lieCentralizer_fixAmb hx _ hu hfu huΓ hcent hr) hc
  refine ⟨E, hreg, hmem, hexp, fun O => ?_⟩
  have hgss := d.isSS_fixEmbed_mul hx _ hfu huΓ hss
  obtain ⟨c, hc⟩ := hθ.2 _ hgss
  have hc' := hexp c hc
  by_cases hO : O ∈ NilReg _ _
  · rw [germ_eq_of_hasGermExpansion (d') ψ hss hc' ((hreg O).mpr hO),
      germ_eq_of_hasGermExpansion d ψ hgss hc hO]
    simp
  · rw [germ_of_not_mem hO, germ_of_not_mem fun h => hO ((hreg O).mp h)]

/-- **The germ at the chosen orbit descends** (Thesis Prop 4.2.1, part 1(iv), and Prop 12.1.1;
Beuzart-Plessis, Astérisque 418, Prop 4.5.1(iv) and Prop 11.2.1), in the form consumed by
`gammaIntegrand`: for `y' ∈ Γ(G'_x, H'_x)`, `u ∈ T_x ∩ Γ(G,H)` with `W'_u = W'_x` and
`y = μ(y') u ∈ Γ(G,H)` (`μ = GSpin.map (fixIsoW x)`),
`c_{θ, O_y}(diag y) = c_{θ'_u, O'_{y'}}(diag' y')` with `O_y = orbitChoice d y`,
`O'_{y'} = orbitChoice d' y'` and `θ'_u = 1_{ω'} · θ(fixEmbed(·) · diag u)`.
Proof: `diag y = fixEmbed(diag' y') · diag u` (`fixEmbed_diag`); with the bijection `E` of
`germ_fixEmbed_mul_diag`, a representative `Y` of `O'_{y'}` has `Φ(Y) ∈ O_y`
(`image_orbitChoice_fixMap_mul`), hence `Y ∈ E(O_y)`, so `E(O_y) = O'_{y'}`. No case
distinction on regularity is needed. -/
theorem germ_orbitChoice_fixMap_mul (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {θ : ↥d.G → ℂ} (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ)
    (ω' : Set ↥(d').G) (hω' : IsOpen ω') (y' : ↥(GSpin (d').QW)) (hy'ω : (d').diag y' ∈ ω')
    (hy' : (d').IsGammaElt y') {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    (hfu : fixedSub u = fixedSub x) (huΓ : d.IsGammaElt u)
    (hyΓ : d.IsGammaElt (GSpin.map (d.fixIsoW x) (d').nondeg y' * u))
    (hcent : ∀ g : ↥d.G, g * d.diag (GSpin.map (d.fixIsoW x) (d').nondeg y' * u) =
      d.diag (GSpin.map (d.fixIsoW x) (d').nondeg y' * u) * g → g * d.diag x = d.diag x * g)
    (hss : IsSS F ((((d').diag y' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) :
    germ d.G d.lie d.bilin ψ θ (d.diag (GSpin.map (d.fixIsoW x) (d').nondeg y' * u))
        (orbitChoice d (GSpin.map (d.fixIsoW x) (d').nondeg y' * u)) =
      germ (d').G (d').lie (d').bilin ψ
        (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag u)) ((d').diag y')
        (orbitChoice (d') y') := by
  have hg : d.fixEmbed hx ((d').diag y') * d.diag u =
      d.diag (GSpin.map (d.fixIsoW x) (d').nondeg y' * u) := by
    rw [d.fixEmbed_diag hx y', map_mul]
  have H := d.germ_fixEmbed_mul_diag hx ψ hxss hθ ω' hω' y' hy'ω hu hfu huΓ hyΓ
    (by rw [hg]; exact hcent) hss
  rw [hg] at H
  obtain ⟨E, -, hmem, -, hgerm⟩ := H
  have himg := d.image_orbitChoice_fixMap_mul hx y' hy' hu hfu hyΓ
  have hout := out_mem_nilOrbitSet (orbitChoice (d') y')
  have hΦ : _ ∈ Subtype.val '' nilOrbitSet
      (orbitChoice d (GSpin.map (d.fixIsoW x) (d').nondeg y' * u)) :=
    himg ▸ Set.mem_image_of_mem _ (Set.mem_image_of_mem Subtype.val hout)
  obtain ⟨Z, ⟨hZn, hZO⟩, hZY⟩ :=
    hmem _ _ (Quotient.out (orbitChoice (d') y')).property.1 hΦ
  have hEO : E (orbitChoice d (GSpin.map (d.fixIsoW x) (d').nondeg y' * u)) =
      orbitChoice (d') y' := by
    rw [← hZO, ← hout.2]
    congr 1
    exact Subtype.ext hZY
  rw [← hEO, hgerm]

/-- **The integrand of `m_{geom,s}` along the fixed-space descent** (Thesis (6.5.9), (6.5.12),
(6.5.13) and Prop 12.1.1; Beuzart-Plessis, Astérisque 418, (11.2.11) and Prop 11.2.1): for
`y' ∈ Γ(G'_x, H'_x)`, `u ∈ T_x ∩ Γ(G,H)` with `W'_u = W'_x`, `y = μ(y') u ∈ Γ(G,H)`,
`G_{diag y} ⊆ G_x` (on `G = GSpin(W) × GSpin(V)`) and
`D^G(diag y) = D^{G'_x}(diag' y') D^G(diag u)` (both supplied on the descent domain by the
transport clause of `exists_descentDomain`),
`D^G(y)^{1/2} c_{θ,O_y}(y) Δ(y)^{s−1/2} =
  D^G(u)^{1/2} Δ(u)^{s−1/2} · D^{G'_x}(y')^{1/2} c_{θ'_u,O'_{y'}}(y') Δ'(y')^{s−1/2}`,
stated with the tori `T_y` of `d` and `T'_{y'}` of `d'`, at which both integrands are not cut off.
Ingredients: `germ_orbitChoice_fixMap_mul` and `Δ(y) = Δ'(y') Δ(u)` (`deltaGGP_fixMap_mul`). -/
theorem gammaIntegrand_fixMap_mul (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {θ : ↥d.G → ℂ} (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ)
    (ω' : Set ↥(d').G) (hω' : IsOpen ω') (y' : ↥(GSpin (d').QW)) (hy'ω : (d').diag y' ∈ ω')
    (hy' : (d').IsGammaElt y') {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    (hfu : fixedSub u = fixedSub x) (huΓ : d.IsGammaElt u)
    (hyΓ : d.IsGammaElt (GSpin.map (d.fixIsoW x) (d').nondeg y' * u))
    (hcent : ∀ g : ↥d.G, g * d.diag (GSpin.map (d.fixIsoW x) (d').nondeg y' * u) =
      d.diag (GSpin.map (d.fixIsoW x) (d').nondeg y' * u) * g → g * d.diag x = d.diag x * g)
    (hD : weylDisc d.lie ((d.diag (GSpin.map (d.fixIsoW x) (d').nondeg y' * u) : ↥d.G) :
        d.ambientˣ) = weylDisc (d').lie ((((d').diag y' : ↥(d').G)) : (d').ambientˣ) *
        weylDisc d.lie ((d.diag u : ↥d.G) : d.ambientˣ))
    (s : ℝ) :
    gammaIntegrand ψ d θ (d.torusOf (GSpin.map (d.fixIsoW x) (d').nondeg y' * u)) s
        (GSpin.map (d.fixIsoW x) (d').nondeg y' * u) =
      ((Real.sqrt (weylDisc d.lie ((d.diag u : ↥d.G) : d.ambientˣ)) *
          deltaGGP d u ^ (s - 1 / 2) : ℝ) : ℂ) *
        gammaIntegrand ψ (d') (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag u))
          ((d').torusOf y') s y' := by
  have hss := isSS_diag_of_isSS (d') hy'.1
  have hgerm := d.germ_orbitChoice_fixMap_mul hx ψ hxss hθ ω' hω' y' hy'ω hy' hu hfu huΓ hyΓ
    hcent hss
  have hΔ := d.deltaGGP_fixMap_mul hx y' hu (fixedSub_inf_movedSub_of_isSS _ hy'.1)
    (fixedSub_inf_movedSub_of_isSS _ huΓ.1)
  unfold gammaIntegrand
  simp only [hyΓ, hy', and_self, ↓reduceIte]
  rw [hgerm, hD, hΔ,
    Real.sqrt_mul (by unfold weylDisc; split_ifs <;> simp [absF_nonneg]),
    Real.mul_rpow (deltaGGP_nonneg _ _) (deltaGGP_nonneg _ _)]
  push_cast
  ring

end GGPData

end GSpinGGP
