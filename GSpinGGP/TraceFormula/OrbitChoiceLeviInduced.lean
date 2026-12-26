/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.OrbitChoiceLeviTransport
import GSpinGGP.Literature.InducedOrbit

/-!
# The induced orbit of `O_{μ t}`, with Waldspurger's facts discharged

`orbitChoice_isInducedFrom_iff_of_conj` and its swapped twin take as hypotheses the facts `hE`
(some regular orbit of `𝔩_y` induces `g O_{μ t} g⁻¹`) and `hU` (the `𝔩_y`-parts of two elements of
`g O_{μ t} g⁻¹ ∩ (𝔩_y + 𝔲_y)` are `M_y(F)`-conjugate) of Waldspurger, arXiv 0904.0314, §2.3, p. 17.
Here they are derived from the cited `waldspurger_regular_isInducedFrom`, which states them for
every regular nilpotent orbit of `𝔤_y`: `g O_{μ t} g⁻¹` is such an orbit
(`conjAd_image_nilOrbitSet_of_forall_nilReg`) because `O_{μ t}` is regular
(`orbitChoice_mem_nilReg_iff_map`, from the regularity of `O_t` and the decompositions
`W ≅ H^a ⊥ W̃`, `V ≅ H^b ⊥ Ṽ`), `y = m p m⁻¹` lies in `M(F)` (`GSpin.map_mem_flagLevi`) and `y` is
semisimple (it is conjugate to `diag(μ t)` with `t ∈ Γ(G̃,H̃)`, so `μ t ∈ Γ(G,H)`).  Used in the
proof of Thesis Lemma 7.3.1.

## Main results

* `GGPData.orbitChoice_isInducedFrom_iff_of_conj'` and `..._swap'`: the two statements without the
  hypotheses `hE`, `hU`.
-/

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- `y = g · diag(x) · g⁻¹` is semisimple for semisimple `x ∈ GSpin(W)(F)`. -/
theorem isSS_conj_diag {x : ↥(GSpin d.QW)}
    (hx : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW)) {g y : d.ambientˣ}
    (hgy : g * ((d.diag x : d.G) : d.ambientˣ) * g⁻¹ = y) : IsSS F (y : d.ambient) := by
  rw [← hgy, Units.val_mul, Units.val_mul]
  exact (isSS_units_conj g _).2 (isSS_diag_of_isSS d hx)

/-- **`g O_{μ t} g⁻¹` is induced from a unique regular orbit `O₀` of `𝔩_y`, which contains
`m (C + Φ(O_t)) m⁻¹`** (`orbitChoice_isInducedFrom_iff_of_conj` with Waldspurger's `hE`, `hU`
discharged by `waldspurger_regular_isInducedFrom`; Thesis Lemma 7.3.1).  The decompositions
`W ≅ H^a ⊥ W̃`, `V ≅ H^b ⊥ Ṽ` (`hW`, `hV`) give the regularity of `O_{μ t}` from that of
`O_t`. -/
theorem orbitChoice_isInducedFrom_iff_of_conj' (L : d.FlagLeviDatum) {d' : GGPData F}
    (jW : d'.QW →qᵢ d.QW) (jV : d'.QV →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap) {a b : ℕ}
    (hW : Nonempty (d.QW.IsometryEquiv ((hypForm F a).prod d'.QW)))
    (hV : Nonempty (d.QV.IsometryEquiv ((hypForm F b).prod d'.QV)))
    (t : ↥(GSpin d'.QW)) (ht : d'.IsGammaElt t) (hreg : orbitChoice d' t ∈ NilReg _ _)
    {y m g : d.ambientˣ} (hm : m ∈ L.Mamb) (hg : g ∈ d.G)
    (hmy : m * ((d.pair (GSpin.map jW d'.nondeg t, GSpin.map jV d'.nondeg_QV (d'.incl t)) :
      d.G) : d.ambientˣ) * m⁻¹ = y)
    (hgy : g * ((d.diag (GSpin.map jW d'.nondeg t) : d.G) : d.ambientˣ) * g⁻¹ = y) :
    ∃ O₀ ∈ NilReg (grpCentralizer L.Mamb y) (lieCentralizer L.lie (y : d.ambient)),
      (∃ X ∈ Subtype.val '' nilOrbitSet (orbitChoice d' t), ∃ C ∈ L.lie,
        (∀ z : d'.ambient,
          Commute C ((CliffordAlgebra.map jW z.1, CliffordAlgebra.map jV z.2) : d.ambient)) ∧
        conjAd F m (C + ((CliffordAlgebra.map jW X.1, CliffordAlgebra.map jV X.2) : d.ambient)) ∈
          Subtype.val '' nilOrbitSet O₀) ∧
      ∀ O', IsInducedFrom (lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient) : Set d.ambient)
        (conjAd F g '' (Subtype.val '' nilOrbitSet (orbitChoice d (GSpin.map jW d'.nondeg t))))
        (Subtype.val '' nilOrbitSet O') ↔ O' = O₀ := by
  have hμ : d.IsGammaElt (GSpin.map jW d'.nondeg t) := (isGammaElt_map_iff jW t).2 ht
  have hregμ := (d.orbitChoice_mem_nilReg_iff_map hW hV jW ht).1 hreg
  have hpL : d.pair (GSpin.map jW d'.nondeg t, GSpin.map jV d'.nondeg_QV (d'.incl t)) ∈ L.M :=
    ⟨GSpin.map_mem_flagLevi jW d'.nondeg L.bW L.wtW L.hsW.orth hW0 _,
      GSpin.map_mem_flagLevi jV d'.nondeg_QV L.bV L.wtV L.hsV.orth hV0 _⟩
  have hpM : ((d.pair (GSpin.map jW d'.nondeg t, GSpin.map jV d'.nondeg_QV (d'.incl t)) :
      d.G) : d.ambientˣ) ∈ L.Mamb := ⟨_, hpL, rfl⟩
  have hyM : y ∈ L.Mamb := hmy ▸ L.Mamb.mul_mem (L.Mamb.mul_mem hm hpM) (L.Mamb.inv_mem hm)
  have hEU := conjAd_image_nilOrbitSet_of_forall_nilReg d.conj_mem_lie_of_mem hg hgy hregμ
    (P := fun S => (∃ O₁ ∈ NilReg (grpCentralizer L.Mamb y) (lieCentralizer L.lie (y : d.ambient)),
        IsInducedFrom (lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient) : Set d.ambient)
          S (Subtype.val '' nilOrbitSet O₁)) ∧
      ∀ Y ∈ lieCentralizer L.lie (y : d.ambient), ∀ Y' ∈ lieCentralizer L.lie (y : d.ambient),
        ∀ N ∈ lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient),
        ∀ N' ∈ lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient),
        Y + N ∈ S → Y' + N' ∈ S → ∃ m' ∈ grpCentralizer L.Mamb y,
          (m' : d.ambient) * Y * ((m'⁻¹ : d.ambientˣ) : d.ambient) = Y')
    (fun O hO => waldspurger_regular_isInducedFrom d L y hyM (isSS_conj_diag hμ.1 hgy) O hO)
  exact orbitChoice_isInducedFrom_iff_of_conj L jW jV hW0 hV0 t ht hreg hm hg hmy hgy hEU.1 hEU.2

/-- **`g O_{μ t} g⁻¹` is induced from a unique regular orbit `O₀` of `𝔩_y`, swapped Levi
embedding** (`orbitChoice_isInducedFrom_iff_of_conj_swap` with Waldspurger's `hE`, `hU`
discharged by `waldspurger_regular_isInducedFrom`; Thesis Lemma 7.3.1).  The decompositions
`W ≅ H^a ⊥ Ṽ`, `V ≅ H^b ⊥ W̃` (`hW`, `hV`) give the regularity of `O_{μ t}` from that of
`O_t`. -/
theorem orbitChoice_isInducedFrom_iff_of_conj_swap' (L : d.FlagLeviDatum) {d' : GGPData F}
    (jW : d'.QV →qᵢ d.QW) (jV : d'.QW →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap) {a b : ℕ}
    (hW : Nonempty (d.QW.IsometryEquiv ((hypForm F a).prod d'.QV)))
    (hV : Nonempty (d.QV.IsometryEquiv ((hypForm F b).prod d'.QW)))
    (t : ↥(GSpin d'.QW)) (ht : d'.IsGammaElt t) (hreg : orbitChoice d' t ∈ NilReg _ _)
    {y m g : d.ambientˣ} (hm : m ∈ L.Mamb) (hg : g ∈ d.G)
    (hmy : m * ((d.pair (GSpin.map jW d'.nondeg_QV (d'.incl t), GSpin.map jV d'.nondeg t) :
      d.G) : d.ambientˣ) * m⁻¹ = y)
    (hgy : g * ((d.diag (GSpin.map (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg
      t) : d.G) : d.ambientˣ) * g⁻¹ = y) :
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
  have hμ : d.IsGammaElt (GSpin.map (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ)) d'.nondeg
      t) := (isGammaElt_map_iff _ t).2 ht
  have hregμ := (d.orbitChoice_mem_nilReg_iff_map_swap hW hV jW ht).1 hreg
  have hpL : d.pair (GSpin.map jW d'.nondeg_QV (d'.incl t), GSpin.map jV d'.nondeg t) ∈ L.M :=
    ⟨GSpin.map_mem_flagLevi jW d'.nondeg_QV L.bW L.wtW L.hsW.orth hW0 _,
      GSpin.map_mem_flagLevi jV d'.nondeg L.bV L.wtV L.hsV.orth hV0 _⟩
  have hpM : ((d.pair (GSpin.map jW d'.nondeg_QV (d'.incl t), GSpin.map jV d'.nondeg t) :
      d.G) : d.ambientˣ) ∈ L.Mamb := ⟨_, hpL, rfl⟩
  have hyM : y ∈ L.Mamb := hmy ▸ L.Mamb.mul_mem (L.Mamb.mul_mem hm hpM) (L.Mamb.inv_mem hm)
  have hEU := conjAd_image_nilOrbitSet_of_forall_nilReg d.conj_mem_lie_of_mem hg hgy hregμ
    (P := fun S => (∃ O₁ ∈ NilReg (grpCentralizer L.Mamb y) (lieCentralizer L.lie (y : d.ambient)),
        IsInducedFrom (lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient) : Set d.ambient)
          S (Subtype.val '' nilOrbitSet O₁)) ∧
      ∀ Y ∈ lieCentralizer L.lie (y : d.ambient), ∀ Y' ∈ lieCentralizer L.lie (y : d.ambient),
        ∀ N ∈ lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient),
        ∀ N' ∈ lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient),
        Y + N ∈ S → Y' + N' ∈ S → ∃ m' ∈ grpCentralizer L.Mamb y,
          (m' : d.ambient) * Y * ((m'⁻¹ : d.ambientˣ) : d.ambient) = Y')
    (fun O hO => waldspurger_regular_isInducedFrom d L y hyM (isSS_conj_diag hμ.1 hgy) O hO)
  exact orbitChoice_isInducedFrom_iff_of_conj_swap L jW jV hW0 hV0 t ht hreg hm hg hmy hgy
    hEU.1 hEU.2

end GGPData

end GSpinGGP

private theorem planted_type_error : (1 : Nat) = 2 := rfl
