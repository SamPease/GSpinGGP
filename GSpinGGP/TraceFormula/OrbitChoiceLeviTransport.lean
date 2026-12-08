/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.OrbitChoiceLeviWitness
import GSpinGGP.GGP.LeviTransport
import GSpinGGP.Foundations.NilOrbitConj

/-!
# The induced orbit of `O_{μ t}` for an arbitrary Levi embedding

`orbitChoice_isInducedFrom_iff` (and its swapped twin) assume a Levi embedding normalized by
`j_V ∘ (W̃ ⊆ Ṽ) = (W ⊆ V) ∘ j_W`, so that `ι(diag' t)` is literally `diag (μ t)`.  For the
embeddings `j_W`, `j_V` of an arbitrary Levi embedding (`IsLeviEmbedding`,
`exists_flagLeviDatum_ncard_relConjClasses`) the two isometric embeddings `j_V ∘ (W̃ ⊆ Ṽ)` and
`(W ⊆ V) ∘ j_W` of `W̃` into `V` differ by `P(v)`, `v ∈ GSpin(V)` (`exists_specPIso_comp_eq`); the
flag Levi datum `L.conjV v` is then normalized, and conjugation by `(1, v⁻¹)` carries its
witness back to `L` at the point `p = (C(j_W) t, C(j_V)(incl' t))` (the representative of `ι(diag' t)`
in `M`).  The statement is then for any representative `m p m⁻¹` (`m ∈ M`) of the `M(F)`-class of
`p` and any `g ∈ G(F)` with `g · diag(μ t) · g⁻¹ = m p m⁻¹`: the set `g O_{μ t} g⁻¹` does not depend
on `g` (`conjAd_image_nilOrbitSet_eq_of_conj_eq`), as in Waldspurger, arXiv 0904.0314, §2.3, p. 15.
Used in the proof of Thesis Lemma 7.3.1.

## Main results

* `GGPData.isInducedFrom_iff_of_conjV_witness`: the transport of a witness.
* `GGPData.orbitChoice_isInducedFrom_iff_of_conj` and `..._swap`: `g O_{μ t} g⁻¹` is induced from
  exactly one orbit `O₀` of `𝔩_{m p m⁻¹}`, regular, containing `m (C + Φ(X)) m⁻¹` for some
  `X ∈ O_t`, `C ∈ 𝔩` commuting with `Φ(𝔤̃)`; the facts `hE`, `hU` of Waldspurger, arXiv 0904.0314,
  p. 17, are hypotheses.
-/

open Module

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- **A witness for `L.conjV v`, carried back to `L`.**  Let `Y ∈ 𝔩′_x` (`𝔩′` of `L.conjV v`)
be nilpotent, `N ∈ 𝔲′_x`, with `Y + N` in the `G_x(F)`-orbit `O`; let `u = (1, v⁻¹)`, `m ∈ M`,
`g ∈ G(F)` with `(m u) x (m u)⁻¹ = g x g⁻¹ = y`.  Given Waldspurger's `hE`, `hU` (arXiv 0904.0314,
§2.3, p. 17) for `g O g⁻¹` at `y`, the orbit `O₀` of `m u Y (m u)⁻¹` in `𝔩_y` is regular and is the
only orbit of `𝔩_y` from which `g O g⁻¹` is induced (`isInducedFrom_iff_eq_of_witness`). -/
theorem isInducedFrom_iff_of_conjV_witness (L : d.FlagLeviDatum) (v : GSpin d.QV)
    {x : d.ambientˣ} (O : NilOrbit (grpCentralizer d.G x) (lieCentralizer d.lie (x : d.ambient)))
    {Y N : d.ambient} (hY : Y ∈ lieCentralizer (L.conjV v).lie (x : d.ambient))
    (hnil : IsNilpotent Y)
    (hN : N ∈ lieCentralizer (d.unipLie (L.conjV v).FW (L.conjV v).FV) (x : d.ambient))
    (hO : Y + N ∈ Subtype.val '' nilOrbitSet O) {y m g : d.ambientˣ} (hm : m ∈ L.Mamb)
    (hg : g ∈ d.G) (hmy : (m * ((d.pair (1, v⁻¹) : d.G) : d.ambientˣ)) * x *
      (m * ((d.pair (1, v⁻¹) : d.G) : d.ambientˣ))⁻¹ = y)
    (hgy : g * x * g⁻¹ = y)
    (hE : ∃ O₁ ∈ NilReg (grpCentralizer L.Mamb y) (lieCentralizer L.lie (y : d.ambient)),
      IsInducedFrom (lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient) : Set d.ambient)
        (conjAd F g '' (Subtype.val '' nilOrbitSet O)) (Subtype.val '' nilOrbitSet O₁))
    (hU : ∀ Y ∈ lieCentralizer L.lie (y : d.ambient), ∀ Y' ∈ lieCentralizer L.lie (y : d.ambient),
      ∀ N ∈ lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient),
      ∀ N' ∈ lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient),
      Y + N ∈ conjAd F g '' (Subtype.val '' nilOrbitSet O) →
      Y' + N' ∈ conjAd F g '' (Subtype.val '' nilOrbitSet O) →
      ∃ m' ∈ grpCentralizer L.Mamb y,
        (m' : d.ambient) * Y * ((m'⁻¹ : d.ambientˣ) : d.ambient) = Y') :
    ∃ O₀ ∈ NilReg (grpCentralizer L.Mamb y) (lieCentralizer L.lie (y : d.ambient)),
      conjAd F m (conjAd F ((d.pair (1, v⁻¹) : d.G) : d.ambientˣ) Y) ∈
          Subtype.val '' nilOrbitSet O₀ ∧
        ∀ O', IsInducedFrom (lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient) : Set d.ambient)
          (conjAd F g '' (Subtype.val '' nilOrbitSet O)) (Subtype.val '' nilOrbitSet O') ↔
            O' = O₀ := by
  set u : d.ambientˣ := ((d.pair (1, v⁻¹) : d.G) : d.ambientˣ) with hudef
  have hu : u ∈ d.G := (d.pair (1, v⁻¹)).property
  obtain ⟨m₀, hm₀, rfl⟩ := hm
  simp only [Subgroup.coe_subtype] at hmy ⊢
  have hmG : ((m₀ : d.G) : d.ambientˣ) ∈ d.G := m₀.property
  -- `u Y u⁻¹ ∈ 𝔩_{u x u⁻¹}`, `u N u⁻¹ ∈ 𝔲_{u x u⁻¹}`
  have hYL : conjAd F u Y ∈ L.lie :=
    (L.conj_inr_inv_mem_lie_iff v Y).2 (mem_lieCentralizer.1 hY).1
  have hNU : conjAd F u N ∈ d.unipLie L.FW L.FV :=
    (L.conj_inr_inv_mem_unipLie_iff v N).2 (mem_lieCentralizer.1 hN).1
  have hY1 := conjAd_mem_lieCentralizer hY hYL
  have hN1 := conjAd_mem_lieCentralizer hN hNU
  -- then conjugate by `m ∈ M`
  have hY2 := conjAd_mem_lieCentralizer hY1 (L.conj_mem_lie ⟨m₀, hm₀, rfl⟩ hYL)
  have hN2 := conjAd_mem_lieCentralizer hN1 (L.conj_mem_unipLie hm₀ hNU)
  have hpt : ((m₀ : d.G) : d.ambientˣ) * (u * x * u⁻¹) * ((m₀ : d.G) : d.ambientˣ)⁻¹ = y := by
    rw [← hmy]; group
  simp only [Subgroup.coe_subtype] at hY2 hN2
  rw [hpt] at hY2 hN2
  have hnil₀ : IsNilpotent (conjAd F ((m₀ : d.G) : d.ambientˣ) (conjAd F u Y)) :=
    (hnil.map (conjAd F u)).map (conjAd F ((m₀ : d.G) : d.ambientˣ))
  let O₀ : NilOrbit (grpCentralizer L.Mamb y) (lieCentralizer L.lie (y : d.ambient)) :=
    Quotient.mk _ ⟨_, hY2, hnil₀⟩
  have hY₀ : conjAd F ((m₀ : d.G) : d.ambientˣ) (conjAd F u Y) ∈
      Subtype.val '' nilOrbitSet O₀ := ⟨⟨_, hY2⟩, ⟨hnil₀, rfl⟩, rfl⟩
  have hO₀ : conjAd F ((m₀ : d.G) : d.ambientˣ) (conjAd F u Y) +
      conjAd F ((m₀ : d.G) : d.ambientˣ) (conjAd F u N) ∈
        conjAd F g '' (Subtype.val '' nilOrbitSet O) := by
    rw [← conjAd_image_nilOrbitSet_eq_of_conj_eq d.conj_mem_lie_of_mem (d.G.mul_mem hmG hu) hg
      (hmy.trans hgy.symm) O]
    refine ⟨Y + N, hO, ?_⟩
    simp only [map_add, conjAd_apply, Units.val_mul, mul_inv_rev, mul_assoc]
  obtain ⟨hreg, hiff⟩ := isInducedFrom_iff_eq_of_witness hE hU hY₀ hN2 hO₀
  exact ⟨O₀, hreg, hY₀, hiff⟩

/-- `dim W̃ < dim V` for an isometric embedding `W̃ → W`. -/
theorem finrank_lt_finrank_V_of_W {d' : GGPData F} (jW : d'.QW →qᵢ d.QW) :
    finrank F (Fin d'.m → F) < finrank F d.V := by
  have h := LinearMap.finrank_le_finrank_of_injective (injective_of_isNondeg jW d'.nondeg)
  simp only [Module.finrank_prod, Module.finrank_fin_fun] at h ⊢
  omega

/-- `dim W̃ < dim V` for an isometric embedding `Ṽ → W`. -/
theorem finrank_lt_finrank_V_of_V {d' : GGPData F} (jW : d'.QV →qᵢ d.QW) :
    finrank F (Fin d'.m → F) < finrank F d.V := by
  have h := LinearMap.finrank_le_finrank_of_injective (injective_of_isNondeg jW d'.nondeg_QV)
  simp only [Module.finrank_prod, Module.finrank_fin_fun] at h ⊢
  omega

/-- **`g O_{μ t} g⁻¹` is induced from a unique regular orbit `O₀` of `𝔩_y`, which contains
`m (C + Φ(O_t)) m⁻¹`**, for the embeddings `j_W : W̃ → W`, `j_V : Ṽ → V` of a (non-swapped) Levi
embedding, with no normalization (Thesis Lemma 7.3.1; Waldspurger, arXiv 0904.0314, §2.3,
pp. 15–17).  Here `μ = C(j_W)`, `Φ(X) = (C(j_W) X_W, C(j_V) X_V)`, `p = Φ(diag' t)` is the
representative of `ι(diag' t)` in `M`, `y = m p m⁻¹` with `m ∈ M`, and `g ∈ G(F)` is any element
with `g · diag(μ t) · g⁻¹ = y`.  The facts `hE` (some regular orbit of `𝔩_y` induces
`g O_{μ t} g⁻¹`) and `hU` (the `𝔩_y`-parts of two elements of `g O_{μ t} g⁻¹ ∩ (𝔩_y + 𝔲_y)` are
`M_y`-conjugate) are those of Waldspurger, p. 17, taken as hypotheses; there `hE` is stated
without proof and `hU` is proved.  They follow from the same statements for every regular orbit
of `𝔤_y` (`conjAd_image_nilOrbitSet_of_forall_nilReg`).

Proof: `j_V ∘ (W̃ ⊆ Ṽ) = P(v)⁻¹ ∘ (W ⊆ V) ∘ j_W` for some `v ∈ GSpin(V)`
(`exists_specPIso_comp_eq`); `orbitChoice_levi_witness` applies to the normalized datum
`L.conjV v` with `j_V' = P(v) ∘ j_V`, and `isInducedFrom_iff_of_conjV_witness` carries its witness
back along `(1, v⁻¹)`, which conjugates `diag(μ t)` to `p`. -/
theorem orbitChoice_isInducedFrom_iff_of_conj (L : d.FlagLeviDatum) {d' : GGPData F}
    (jW : d'.QW →qᵢ d.QW) (jV : d'.QV →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap)
    (t : ↥(GSpin d'.QW)) (ht : d'.IsGammaElt t) (hreg : orbitChoice d' t ∈ NilReg _ _)
    {y m g : d.ambientˣ} (hm : m ∈ L.Mamb) (hg : g ∈ d.G)
    (hmy : m * ((d.pair (GSpin.map jW d'.nondeg t, GSpin.map jV d'.nondeg_QV (d'.incl t)) :
      d.G) : d.ambientˣ) * m⁻¹ = y)
    (hgy : g * ((d.diag (GSpin.map jW d'.nondeg t) : d.G) : d.ambientˣ) * g⁻¹ = y)
    (hE : ∃ O₁ ∈ NilReg (grpCentralizer L.Mamb y) (lieCentralizer L.lie (y : d.ambient)),
      IsInducedFrom (lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient) : Set d.ambient)
        (conjAd F g '' (Subtype.val '' nilOrbitSet (orbitChoice d (GSpin.map jW d'.nondeg t))))
        (Subtype.val '' nilOrbitSet O₁))
    (hU : ∀ Y ∈ lieCentralizer L.lie (y : d.ambient), ∀ Y' ∈ lieCentralizer L.lie (y : d.ambient),
      ∀ N ∈ lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient),
      ∀ N' ∈ lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient),
      Y + N ∈ conjAd F g ''
        (Subtype.val '' nilOrbitSet (orbitChoice d (GSpin.map jW d'.nondeg t))) →
      Y' + N' ∈ conjAd F g ''
        (Subtype.val '' nilOrbitSet (orbitChoice d (GSpin.map jW d'.nondeg t))) →
      ∃ m' ∈ grpCentralizer L.Mamb y,
        (m' : d.ambient) * Y * ((m'⁻¹ : d.ambientˣ) : d.ambient) = Y') :
    ∃ O₀ ∈ NilReg (grpCentralizer L.Mamb y) (lieCentralizer L.lie (y : d.ambient)),
      (∃ X ∈ Subtype.val '' nilOrbitSet (orbitChoice d' t), ∃ C ∈ L.lie,
        (∀ z : d'.ambient,
          Commute C ((CliffordAlgebra.map jW z.1, CliffordAlgebra.map jV z.2) : d.ambient)) ∧
        conjAd F m (C + ((CliffordAlgebra.map jW X.1, CliffordAlgebra.map jV X.2) : d.ambient)) ∈
          Subtype.val '' nilOrbitSet O₀) ∧
      ∀ O', IsInducedFrom (lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient) : Set d.ambient)
        (conjAd F g '' (Subtype.val '' nilOrbitSet (orbitChoice d (GSpin.map jW d'.nondeg t))))
        (Subtype.val '' nilOrbitSet O') ↔ O' = O₀ := by
  obtain ⟨v, hv⟩ := exists_specPIso_comp_eq d'.nondeg d.nondeg_QV
    (jV.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ))
    ((QuadraticMap.Isometry.inl d.QW d.QZ).comp jW) (finrank_lt_finrank_V_of_W jW)
  set jV' := (specPIso v).toIsometry.comp jV with hjV'
  have hV0' : wtSpan (L.conjV v).bV (L.conjV v).wtV 0 = LinearMap.range jV'.toLinearMap := by
    rw [L.wtSpan_conjV, hV0, ← LinearMap.range_comp]
    rfl
  have hnorm' : jV'.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ) =
      (QuadraticMap.Isometry.inl d.QW d.QZ).comp jW := hv
  obtain ⟨X, hX, C', hC', hcomm', hCA', hnil', N', hN', hO'⟩ :=
    orbitChoice_levi_witness (L.conjV v) jW jV' hW0 hV0' hnorm' t ht hreg
  set u : d.ambientˣ := ((d.pair (1, v⁻¹) : d.G) : d.ambientˣ) with hudef
  -- conjugation by `u = (1, v⁻¹)` turns `Φ' = (C(j_W), C(j_V'))` into `Φ`
  have hΦ : ∀ z : d'.ambient,
      conjAd F u ((CliffordAlgebra.map jW z.1, CliffordAlgebra.map jV' z.2) : d.ambient) =
        (CliffordAlgebra.map jW z.1, CliffordAlgebra.map jV z.2) := fun z => by
    rw [hudef, FlagLeviDatum.conj_inr_apply, hjV', map_specPIso_comp]
    simp [mul_assoc]
  -- `u · diag(μ t) · u⁻¹ = p`
  have hinc : d.incl (GSpin.map jW d'.nondeg t) =
      v * GSpin.map jV d'.nondeg_QV (d'.incl t) * v⁻¹ :=
    (map_incl_eq_incl_map jW jV' hnorm' t).symm.trans
      (GSpin.map_specPIso_comp v jV d'.nondeg_QV (d'.incl t))
  have hp : d.pair (1, v⁻¹) * d.diag (GSpin.map jW d'.nondeg t) * (d.pair (1, v⁻¹))⁻¹ =
      d.pair (GSpin.map jW d'.nondeg t, GSpin.map jV d'.nondeg_QV (d'.incl t)) := by
    rw [show d.diag (GSpin.map jW d'.nondeg t) =
      d.pair (GSpin.map jW d'.nondeg t, d.incl (GSpin.map jW d'.nondeg t)) from rfl, hinc,
      ← map_inv, ← map_mul, ← map_mul]
    congr 1
    ext <;> simp [mul_assoc]
  have hux : u * ((d.diag (GSpin.map jW d'.nondeg t) : d.G) : d.ambientˣ) * u⁻¹ =
      ((d.pair (GSpin.map jW d'.nondeg t, GSpin.map jV d'.nondeg_QV (d'.incl t)) : d.G) :
        d.ambientˣ) := by
    rw [← hp]; simp [hudef]
  have hmy' : (m * u) * ((d.diag (GSpin.map jW d'.nondeg t) : d.G) : d.ambientˣ) * (m * u)⁻¹ =
      y := by
    rw [← hmy, ← hux]; group
  obtain ⟨O₀, hreg₀, hY₀, hiff⟩ := isInducedFrom_iff_of_conjV_witness L v _ hCA' hnil' hN' hO'
    hm hg hmy' hgy hE hU
  refine ⟨O₀, hreg₀, ⟨X, hX, conjAd F u C', (L.conj_inr_inv_mem_lie_iff v C').2 hC',
    fun z => ?_, ?_⟩, hiff⟩
  · rw [← hΦ z]
    exact (hcomm' z).map (conjAd F u)
  · rwa [map_add, hΦ X] at hY₀

/-- **`g O_{μ t} g⁻¹` is induced from a unique regular orbit `O₀` of `𝔩_y`, swapped Levi
embedding** (`orbitChoice_isInducedFrom_iff_of_conj` for `j_W : Ṽ → W`, `j_V : W̃ → V` with no
normalization; Thesis Lemma 7.3.1; Waldspurger, arXiv 0904.0314, §2.3, p. 17 and §7.2, p. 123).
Here `μ = C(j_W ∘ (W̃ ⊆ Ṽ))`, `Φ(X) = (C(j_W) X_V, C(j_V) X_W)`, `p = Φ(diag' t)`,
`y = m p m⁻¹` with `m ∈ M`, and `g ∈ G(F)` with `g · diag(μ t) · g⁻¹ = y`; `hE`, `hU` as there.
Proof: as the non-swapped case, with `j_V = P(v)⁻¹ ∘ (W ⊆ V) ∘ j_W ∘ (W̃ ⊆ Ṽ)` and
`orbitChoice_levi_witness_swap`. -/
theorem orbitChoice_isInducedFrom_iff_of_conj_swap (L : d.FlagLeviDatum) {d' : GGPData F}
    (jW : d'.QV →qᵢ d.QW) (jV : d'.QW →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap)
    (t : ↥(GSpin d'.QW)) (ht : d'.IsGammaElt t) (hreg : orbitChoice d' t ∈ NilReg _ _)
    {y m g : d.ambientˣ} (hm : m ∈ L.Mamb) (hg : g ∈ d.G)
    (hmy : m * ((d.pair (GSpin.map jW d'.nondeg_QV (d'.incl t), GSpin.map jV d'.nondeg t) :
      d.G) : d.ambientˣ) * m⁻¹ = y)
    (hgy : g * ((d.diag (GSpin.map (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg
      t) : d.G) : d.ambientˣ) * g⁻¹ = y)
    (hE : ∃ O₁ ∈ NilReg (grpCentralizer L.Mamb y) (lieCentralizer L.lie (y : d.ambient)),
      IsInducedFrom (lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient) : Set d.ambient)
        (conjAd F g '' (Subtype.val '' nilOrbitSet (orbitChoice d (GSpin.map
          (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t))))
        (Subtype.val '' nilOrbitSet O₁))
    (hU : ∀ Y ∈ lieCentralizer L.lie (y : d.ambient), ∀ Y' ∈ lieCentralizer L.lie (y : d.ambient),
      ∀ N ∈ lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient),
      ∀ N' ∈ lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient),
      Y + N ∈ conjAd F g '' (Subtype.val '' nilOrbitSet (orbitChoice d (GSpin.map
        (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t))) →
      Y' + N' ∈ conjAd F g '' (Subtype.val '' nilOrbitSet (orbitChoice d (GSpin.map
        (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t))) →
      ∃ m' ∈ grpCentralizer L.Mamb y,
        (m' : d.ambient) * Y * ((m'⁻¹ : d.ambientˣ) : d.ambient) = Y') :
    ∃ O₀ ∈ NilReg (grpCentralizer L.Mamb y) (lieCentralizer L.lie (y : d.ambient)),
      (∃ X ∈ Subtype.val '' nilOrbitSet (orbitChoice d' t), ∃ C ∈ L.lie,
        (∀ z : d'.ambient,
          Commute C ((CliffordAlgebra.map jW z.2, CliffordAlgebra.map jV z.1) : d.ambient)) ∧
        conjAd F m (C + ((CliffordAlgebra.map jW X.2, CliffordAlgebra.map jV X.1) : d.ambient)) ∈
          Subtype.val '' nilOrbitSet O₀) ∧
      ∀ O', IsInducedFrom (lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient) : Set d.ambient)
        (conjAd F g '' (Subtype.val '' nilOrbitSet (orbitChoice d (GSpin.map
          (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t))))
        (Subtype.val '' nilOrbitSet O') ↔ O' = O₀ := by
  obtain ⟨v, hv⟩ := exists_specPIso_comp_eq d'.nondeg d.nondeg_QV jV
    ((QuadraticMap.Isometry.inl d.QW d.QZ).comp (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)))
    (finrank_lt_finrank_V_of_V jW)
  set jV' := (specPIso v).toIsometry.comp jV with hjV'
  have hV0' : wtSpan (L.conjV v).bV (L.conjV v).wtV 0 = LinearMap.range jV'.toLinearMap := by
    rw [L.wtSpan_conjV, hV0, ← LinearMap.range_comp]
    rfl
  obtain ⟨X, hX, C', hC', hcomm', hCA', hnil', N', hN', hO'⟩ :=
    orbitChoice_levi_witness_swap (L.conjV v) jW jV' hW0 hV0' hv t ht hreg
  set u : d.ambientˣ := ((d.pair (1, v⁻¹) : d.G) : d.ambientˣ) with hudef
  have hΦ : ∀ z : d'.ambient,
      conjAd F u ((CliffordAlgebra.map jW z.2, CliffordAlgebra.map jV' z.1) : d.ambient) =
        (CliffordAlgebra.map jW z.2, CliffordAlgebra.map jV z.1) := fun z => by
    rw [hudef, FlagLeviDatum.conj_inr_apply, hjV', map_specPIso_comp]
    simp [mul_assoc]
  set μt := GSpin.map (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg t with hμt
  have hinc : d.incl μt = v * GSpin.map jV d'.nondeg t * v⁻¹ :=
    (map_eq_incl_map_swap jW jV' hv t).symm.trans (GSpin.map_specPIso_comp v jV d'.nondeg t)
  have hμ : μt = GSpin.map jW d'.nondeg_QV (d'.incl t) :=
    GSpin.map_comp jW _ d'.nondeg d'.nondeg_QV t
  have hp : d.pair (1, v⁻¹) * d.diag μt * (d.pair (1, v⁻¹))⁻¹ =
      d.pair (GSpin.map jW d'.nondeg_QV (d'.incl t), GSpin.map jV d'.nondeg t) := by
    rw [show d.diag μt = d.pair (μt, d.incl μt) from rfl, hinc, ← hμ, ← map_inv, ← map_mul,
      ← map_mul]
    congr 1
    ext <;> simp [mul_assoc]
  have hux : u * ((d.diag μt : d.G) : d.ambientˣ) * u⁻¹ =
      ((d.pair (GSpin.map jW d'.nondeg_QV (d'.incl t), GSpin.map jV d'.nondeg t) : d.G) :
        d.ambientˣ) := by
    rw [← hp]; simp [hudef]
  have hmy' : (m * u) * ((d.diag μt : d.G) : d.ambientˣ) * (m * u)⁻¹ = y := by
    rw [← hmy, ← hux]; group
  obtain ⟨O₀, hreg₀, hY₀, hiff⟩ := isInducedFrom_iff_of_conjV_witness L v _ hCA' hnil' hN' hO'
    hm hg hmy' hgy hE hU
  refine ⟨O₀, hreg₀, ⟨X, hX, conjAd F u C', (L.conj_inr_inv_mem_lie_iff v C').2 hC',
    fun z => ?_, ?_⟩, hiff⟩
  · rw [← hΦ z]
    exact (hcomm' z).map (conjAd F u)
  · rwa [map_add, hΦ X] at hY₀

end GGPData

end GSpinGGP
