/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DescentLimit
import GSpinGGP.TraceFormula.FixGerm
import GSpinGGP.TraceFormula.LieTransfer

/-!
# Descent domains at non-diagonal points, and descent of quasi-characters

Let `x ∈ GSpin(W)(F)` be semisimple with `W'_x` nondegenerate, `d' = d.restrictFix x hx` and
`ι = fixEmbed : G'_x(F) → G(F)`.

* `exists_nhds_hcent_weylDisc_fixEmbed_mul_of_mem`: near `(1, x)`, i.e. for `n' ∈ N'` and
  `k ∈ N ∩ T_x`, `G_{ι(n') diag k} ⊆ G_x` and `D^G(ι(n') diag k) = D^{G'_x}(n') D^G(diag k)`.
* `exists_nhds_hcent_weylDisc_fixEmbed_mul`: for every descent domain `(ω', U, Ω)` inside such
  `(N, N')`, the same two facts at **every** `g' ∈ ω'` and every `u ∈ U ∩ T_x` (no regularity of
  `u`, no diagonality of `g'`): the smallness clauses of `IsDescentDomain` conjugate
  `ι(g') diag u` to a central multiple of some `ι(n') diag k` as above.
* `exists_hasGermExpansion_fixEmbed_mul`: a quasi-character `θ` gives a local expansion of
  `θ'_u = 1_{ω'} θ(ι(·) diag u)` at every semisimple `h' ∈ ω'` (`exists_nilOrbitEquiv_fixEmbed_mul`,
  `hasGermExpansion_fixEmbed_mul`).
* `descended_mem_QC`: `θ'_u ∈ QC(G'_x, χ')` (the descent of quasi-characters of Thesis §4.1.1 =
  Beuzart-Plessis, Astérisque 418, Prop 4.1.1(vi), as used in Thesis Prop 12.1.1 = BP Prop 11.2.1).
-/

noncomputable section

open CliffordAlgebra Filter Topology

namespace GSpinGGP

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

local notation "d'" => d.restrictFix x hx

set_option quotPrecheck false in
local notation "Φ" =>
  (CliffordAlgebra.map (GGPData.fixIsoW _ x)).prodMap (CliffordAlgebra.map (GGPData.fixIsoV _ hx))

/-! ## 1. Centralizers and Weyl discriminants at `ι(g') · diag u` -/

/-- **`G_{ι(n') diag k} ⊆ G_x` and `D^G(ι(n') diag k) = D^{G'_x}(n') D^G(diag k)` near `(1, x)`**
(`F` non-archimedean, `x` semisimple), for `k ∈ T_x`: `P = ι(n') diag k` commutes with `diag x`
and tends to `diag x`, so `exists_isOpen_centralizer_le` (in `C(W) × C(V)`) and
`exists_nhds_weylDisc_algHom_mul` (at `a = diag x`, as in `exists_nhds_weylDisc_fixMap_mul`)
apply.  The non-diagonal form of the transport clause of `exists_descentDomain` (Thesis
(6.5.12)–(6.5.13); BP Astérisque 418, (11.2.11)). -/
theorem exists_nhds_hcent_weylDisc_fixEmbed_mul_of_mem
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW)) :
    ∃ N ∈ 𝓝 x, ∃ N' ∈ 𝓝 (1 : ↥(d').G), ∀ n' ∈ N', ∀ k ∈ N, k ∈ d.torusOf x →
      (∀ g : ↥d.G, g * (d.fixEmbed hx n' * d.diag k) = (d.fixEmbed hx n' * d.diag k) * g →
        g * d.diag x = d.diag x * g) ∧
      weylDisc d.lie ((d.fixEmbed hx n' * d.diag k : ↥d.G) : d.ambientˣ) =
        weylDisc (d').lie ((n' : ↥(d').G) : (d').ambientˣ) *
          weylDisc d.lie ((d.diag k : ↥d.G) : d.ambientˣ) := by
  have hdx := isSS_diag_of_isSS d hxss
  obtain ⟨S, hSo, hxS, -, -, hS⟩ := exists_isOpen_centralizer_le (𝕜 := F) hdx
  obtain ⟨U, hU, hUprop⟩ := exists_nhds_weylDisc_algHom_mul Φ (d.fixAmb_injective hx)
    (d').lie d.lie ((d.diag x : ↥d.G) : d.ambientˣ) hdx
    (fun X hX => d.conj_mem_lie (d.diag x) hX)
    (d.commute_fixAmb_of_fixedSub_le hx le_rfl)
    (fun Y hY => ⟨map_mem_gspin_of_isNondeg _ (d').nondeg hY.1,
      map_mem_gspin_of_isNondeg _ (d').nondeg_QV hY.2⟩)
    (fun X hX hc => d.exists_commute_fixAmb_sub hx hX hc)
  let f : ↥(d').G × ↥(GSpin d.QW) → d.ambientˣ := fun p =>
    ((d.fixEmbed hx p.1 * d.diag p.2 : ↥d.G) : d.ambientˣ)
  have hf : Continuous f := continuous_subtypeVal.comp
    (((d.continuous_fixEmbed hx).comp _root_.continuous_fst).mul
      ((continuous_diag d).comp _root_.continuous_snd))
  have hf1 : f (1, x) = ((d.diag x : ↥d.G) : d.ambientˣ) := by simp [f]
  have hS' : (fun a : d.ambientˣ => (a : d.ambient)) ⁻¹' S ∈
      𝓝 ((d.diag x : ↥d.G) : d.ambientˣ) :=
    Units.continuous_val.continuousAt.preimage_mem_nhds (hSo.mem_nhds hxS)
  have h1 : f ⁻¹' (U ∩ (fun a : d.ambientˣ => (a : d.ambient)) ⁻¹' S) ∈
      𝓝 ((1 : ↥(d').G), x) :=
    hf.continuousAt.preimage_mem_nhds (hf1 ▸ inter_mem hU hS')
  obtain ⟨N₁', hN₁', N₁, hN₁, hprod⟩ := mem_nhds_prod_iff.mp h1
  have h2 : (fun u : ↥(GSpin d.QW) => ((d.diag u : ↥d.G) : d.ambientˣ)) ⁻¹' U ∈ 𝓝 x :=
    (continuous_subtypeVal.comp (continuous_diag d)).continuousAt.preimage_mem_nhds hU
  refine ⟨N₁ ∩ _, inter_mem hN₁ h2, N₁', hN₁', fun n' hn' k hk hkT => ?_⟩
  have hmem : f (n', k) ∈ U ∩ (fun a : d.ambientˣ => (a : d.ambient)) ⁻¹' S :=
    hprod (Set.mk_mem_prod hn' hk.1)
  have hkx : k * x = x * k := Subgroup.mem_centralizer_singleton_iff.mp hkT.1
  have hfix : fixedSub x ≤ fixedSub k := fun w hw => by
    have := hkT.2 w hw
    simpa [fixedSub, sub_eq_zero] using this
  have hkx' : Commute (((d.diag k : ↥d.G) : d.ambientˣ) : d.ambient)
      (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) := by
    have := congrArg (fun g => (((d.diag g : ↥d.G) : d.ambientˣ) : d.ambient)) hkx
    simp only [map_mul, Subgroup.coe_mul, Units.val_mul] at this
    exact this
  have hcoe : (((d.fixEmbed hx n' * d.diag k : ↥d.G) : d.ambientˣ) : d.ambient) =
      Φ (((n' : ↥(d').G) : (d').ambientˣ) : (d').ambient) *
        (((d.diag k : ↥d.G) : d.ambientˣ) : d.ambient) := by
    rw [Subgroup.coe_mul, Units.val_mul]; rfl
  have hPx : Commute (((d.fixEmbed hx n' * d.diag k : ↥d.G) : d.ambientˣ) : d.ambient)
      (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) := by
    rw [hcoe]
    exact ((d.commute_fixAmb_of_fixedSub_le hx le_rfl _).symm).mul_left hkx'
  refine ⟨fun g hg => ?_, ?_⟩
  · have hg' : ((g : d.ambientˣ) : d.ambient) *
        (((d.fixEmbed hx n' * d.diag k : ↥d.G) : d.ambientˣ) : d.ambient) =
        (((d.fixEmbed hx n' * d.diag k : ↥d.G) : d.ambientˣ) : d.ambient) *
          ((g : d.ambientˣ) : d.ambient) := by
      have := congrArg (fun w : ↥d.G => ((w : d.ambientˣ) : d.ambient)) hg
      simpa using this
    exact Subtype.ext (Units.ext (hS _ hmem.2 hPx _ hg').eq)
  · have he : ((d.fixEmbed hx n' * d.diag k : ↥d.G) : d.ambientˣ) =
        Units.map (Φ).toMonoidHom ((n' : ↥(d').G) : (d').ambientˣ) *
          ((d.diag k : ↥d.G) : d.ambientˣ) := Units.ext hcoe
    have hmemU : f (n', k) ∈ U := hmem.1
    simp only [f] at hmemU
    rw [he] at hmemU ⊢
    refine hUprop _ _ hmemU hk.2 (fun Y hY => (d').conj_mem_lie _ hY)
      (fun X hX => d.conj_mem_lie _ hX) ?_ hkx' (d.commute_fixAmb_of_fixedSub_le hx hfix)
    rw [← he]
    exact fun X hX => d.conj_mem_lie _ hX

/-- `D^G(z g) = D^G(g)` for `z` central in the ambient algebra (`Ad(z g) = Ad g`). -/
theorem weylDisc_mul_of_central {z : ↥d.G}
    (hz : ∀ a : d.ambient, ((z : d.ambientˣ) : d.ambient) * a = a * ((z : d.ambientˣ) : d.ambient))
    (g : ↥d.G) :
    weylDisc d.lie ((z * g : ↥d.G) : d.ambientˣ) = weylDisc d.lie ((g : ↥d.G) : d.ambientˣ) := by
  have h : conjAd F ((z * g : ↥d.G) : d.ambientˣ) = conjAd F ((g : ↥d.G) : d.ambientˣ) := by
    rw [Subgroup.coe_mul]; exact conjAd_central_mul _ _ hz
  unfold weylDisc
  rw [h]

/-- `ι(y)` commutes with `diag u` in `G(F)` when `u` fixes `W'_x` pointwise
(`commute_fixAmb_of_fixedSub_le`). -/
theorem commute_fixEmbed_diag {u : ↥(GSpin d.QW)} (hfu : fixedSub x ≤ fixedSub u)
    (y : ↥(d').G) : Commute (d.fixEmbed hx y) (d.diag u) :=
  Subtype.ext (Units.ext (d.commute_fixAmb_of_fixedSub_le hx hfu _).symm.eq)

/-- **Transport of `G_ĝ ⊆ G_x` and of the factorization of `D^G` along the smallness clauses**:
if both facts hold at `ι(n') diag k` for `n' ∈ N'` and `k ∈ N ∩ T_x`, and `(ω', U)` satisfy the
smallness clauses of `IsDescentDomain` (every `z ∈ ω'` is `G'_x`-conjugate to `a n'`,
`a ∈ A_{G'_x}(F)`, `n' ∈ N'`; every `u ∈ U ∩ T_x` is `h k h⁻¹ c` with `h ∈ Z(x)`, `k ∈ N ∩ T_x`,
`c ∈ F^×`), they hold at `ι(g') diag u` for all `g' ∈ ω'` and `u ∈ U ∩ T_x`.  Writing
`h = μ(a') t` (`t ∈ T_x`, `centralizer_eq_map_sup`), `ι(g') diag u = m (z ι(n') diag k) m⁻¹` with
`m ∈ G_x` and `z = ι(a) diag c` central (`A_{G'_x}(F)` is the group of scalar pairs when neither
`W'_x` nor `V'_x` is a hyperbolic plane). -/
theorem hcent_weylDisc_fixEmbed_mul_of_conj
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (hW' : ¬ IsHypPlane (d').QW) (hV' : ¬ IsHypPlane (d').QV)
    {N : Set ↥(GSpin d.QW)} {N' : Set ↥(d').G}
    (hNN : ∀ n' ∈ N', ∀ k ∈ N, k ∈ d.torusOf x →
      (∀ g : ↥d.G, g * (d.fixEmbed hx n' * d.diag k) = (d.fixEmbed hx n' * d.diag k) * g →
        g * d.diag x = d.diag x * g) ∧
      weylDisc d.lie ((d.fixEmbed hx n' * d.diag k : ↥d.G) : d.ambientˣ) =
        weylDisc (d').lie ((n' : ↥(d').G) : (d').ambientˣ) *
          weylDisc d.lie ((d.diag k : ↥d.G) : d.ambientˣ))
    {ω' : Set ↥(d').G} (hω'c : ∀ y g : ↥(d').G, g ∈ ω' → y * g * y⁻¹ ∈ ω')
    (hω'N : ∀ z ∈ ω', ∃ (a : ↥(d').AG) (b : ↥(d').G), (a : ↥(d').G)⁻¹ * (b * z * b⁻¹) ∈ N')
    {u : ↥(GSpin d.QW)} (huT : u ∈ d.torusOf x)
    (huN : ∃ (h k : ↥(GSpin d.QW)) (c : Fˣ), h * x = x * h ∧ k ∈ N ∧ k * x = x * k ∧
      (u ∈ d.torusOf x → k ∈ d.torusOf x) ∧ u = h * k * h⁻¹ * scalarGSpin d.QW c)
    {g' : ↥(d').G} (hg' : g' ∈ ω') :
    (∀ g : ↥d.G, g * (d.fixEmbed hx g' * d.diag u) = (d.fixEmbed hx g' * d.diag u) * g →
      g * d.diag x = d.diag x * g) ∧
    weylDisc d.lie ((d.fixEmbed hx g' * d.diag u : ↥d.G) : d.ambientˣ) =
      weylDisc (d').lie ((g' : ↥(d').G) : (d').ambientˣ) *
        weylDisc d.lie ((d.diag u : ↥d.G) : d.ambientˣ) := by
  obtain ⟨h, k, c, hhx, hkN, -, hkT, rfl⟩ := huN
  have hkT' := hkT huT
  -- `h = μ(a') t` with `t ∈ T_x`
  have hh : h ∈ (⊤ : Subgroup ↥(GSpin (d').QW)).map
      (GSpin.map (d.fixIsoW x) (d').nondeg) ⊔ d.torusOf x := by
    have hhx' : h ∈ Subgroup.centralizer {x} := Subgroup.mem_centralizer_singleton_iff.mpr hhx
    rw [centralizer_eq_map_sup d.nondeg (d.fixIsoW x) (d').nondeg hxss d.fixIsoW_range] at hhx'
    rwa [← MonoidHom.range_eq_map]
  obtain ⟨a', -, t, htT, rfl⟩ := d.exists_fixMap_mul_eq_of_mem_sup hx ⊤ le_rfl hh
  have hfix : ∀ {s : ↥(GSpin d.QW)}, s ∈ d.torusOf x → fixedSub x ≤ fixedSub s :=
    fun {s} hs w hw => by
      have := hs.2 w hw
      simpa [fixedSub, sub_eq_zero] using this
  set e' : ↥(d').G := (d').diag a' with he'
  set g'' : ↥(d').G := e'⁻¹ * g' * e' with hg''
  have hg''ω : g'' ∈ ω' := by
    have := hω'c e'⁻¹ g' hg'
    rwa [inv_inv] at this
  obtain ⟨ac, b', hn'⟩ := hω'N g'' hg''ω
  set n' : ↥(d').G := (ac : ↥(d').G)⁻¹ * (b' * g'' * b'⁻¹) with hn'def
  obtain ⟨hcN, hwN⟩ := hNN n' hn' k hkN hkT'
  obtain ⟨c₁, c₂, hac⟩ := (d').exists_eq_scalarPair_of_mem_AG hW' hV' ac.property
  -- notation for the group elements
  set D := d.diag with hD
  set ι := d.fixEmbed hx with hι
  set P : ↥d.G := ι n' * D k with hP
  set z : ↥d.G := ι ac * D (scalarGSpin d.QW c) with hz
  set m : ↥d.G := D (GSpin.map (d.fixIsoW x) (d').nondeg a' * t) * (ι b')⁻¹ with hm
  -- `z` is central in the ambient algebra and in `G(F)`
  have h2 : ∀ a : d.ambient, ((D (scalarGSpin d.QW c) : d.ambientˣ) : d.ambient) * a =
      a * ((D (scalarGSpin d.QW c) : d.ambientˣ) : d.ambient) := fun a => by
    rw [hD, coe_diag_scalarGSpin]; exact Algebra.commutes _ _
  have hzc : ∀ a : d.ambient,
      ((z : d.ambientˣ) : d.ambient) * a = a * ((z : d.ambientˣ) : d.ambient) := by
    intro a
    have h1 : ∀ a : d.ambient, ((ι ac : d.ambientˣ) : d.ambient) * a =
        a * ((ι ac : d.ambientˣ) : d.ambient) := fun a => by
      rw [hι, hac, fixEmbed_scalarPair]; exact d.scalarPair_commute c₁ c₂ a
    rw [hz, Subgroup.coe_mul, Units.val_mul]
    exact ((Commute.mul_left (h1 a) (h2 a)).eq)
  have hzG : ∀ w : ↥d.G, z * w = w * z := fun w =>
    Subtype.ext (Units.ext (by simp only [Subgroup.coe_mul, Units.val_mul]; exact hzc _))
  have hsG : ∀ w : ↥d.G, D (scalarGSpin d.QW c) * w = w * D (scalarGSpin d.QW c) := fun w =>
    Subtype.ext (Units.ext (by simp only [Subgroup.coe_mul, Units.val_mul]; exact h2 _))
  -- `ι(g') diag u = m (z P) m⁻¹`
  have hDt : ∀ y : ↥(d').G, D t * ι y * (D t)⁻¹ = ι y := fun y => by
    rw [((d.commute_fixEmbed_diag hx (hfix htT) y).symm).eq, mul_inv_cancel_right]
  have hDk : ∀ y : ↥(d').G, ι y * D k = D k * ι y := fun y =>
    (d.commute_fixEmbed_diag hx (hfix hkT') y).eq
  have hμ : D (GSpin.map (d.fixIsoW x) (d').nondeg a') = ι e' := (d.fixEmbed_diag hx a').symm
  have hg'eq : ι g' = D (GSpin.map (d.fixIsoW x) (d').nondeg a' * t) * ι g'' *
      (D (GSpin.map (d.fixIsoW x) (d').nondeg a' * t))⁻¹ := by
    rw [map_mul D, hμ]
    calc ι g' = ι e' * ι g'' * (ι e')⁻¹ := by
          rw [hg'', map_mul, map_mul, map_inv]; group
      _ = ι e' * (D t * ι g'' * (D t)⁻¹) * (ι e')⁻¹ := by rw [hDt]
      _ = _ := by group
  have hg''eq : ι g'' * D k = (ι b')⁻¹ * (ι ac * P) * ι b' := by
    have e1 : g'' = b'⁻¹ * ((ac : ↥(d').G) * n') * b' := by
      rw [hn'def]; group
    rw [e1, hP, map_mul, map_mul, map_mul, map_inv]
    calc (ι b')⁻¹ * (ι ac * ι n') * ι b' * D k = (ι b')⁻¹ * (ι ac * ι n') * (ι b' * D k) := by
          group
      _ = (ι b')⁻¹ * (ι ac * ι n') * (D k * ι b') := by rw [hDk]
      _ = _ := by group
  have hX : ι g' * D (GSpin.map (d.fixIsoW x) (d').nondeg a' * t * k *
      (GSpin.map (d.fixIsoW x) (d').nondeg a' * t)⁻¹ * scalarGSpin d.QW c) = m * (z * P) * m⁻¹ := by
    have e2 : ι g' * D (GSpin.map (d.fixIsoW x) (d').nondeg a' * t * k *
        (GSpin.map (d.fixIsoW x) (d').nondeg a' * t)⁻¹ * scalarGSpin d.QW c) =
        D (GSpin.map (d.fixIsoW x) (d').nondeg a' * t) * (ι g'' * D k) *
          (D (GSpin.map (d.fixIsoW x) (d').nondeg a' * t))⁻¹ * D (scalarGSpin d.QW c) := by
      rw [hg'eq]
      simp only [map_mul, map_inv]
      group
    rw [e2, hg''eq]
    calc D (GSpin.map (d.fixIsoW x) (d').nondeg a' * t) * ((ι b')⁻¹ * (ι ac * P) * ι b') *
          (D (GSpin.map (d.fixIsoW x) (d').nondeg a' * t))⁻¹ * D (scalarGSpin d.QW c) =
          m * ι ac * (P * m⁻¹) * D (scalarGSpin d.QW c) := by rw [hm]; group
      _ = m * ι ac * (D (scalarGSpin d.QW c) * (P * m⁻¹)) := by rw [hsG (P * m⁻¹)]; group
      _ = m * (z * P) * m⁻¹ := by rw [hz]; group
  -- `m` commutes with `diag x`
  have hmx : Commute m (D x) := by
    have h1 : Commute (D (GSpin.map (d.fixIsoW x) (d').nondeg a' * t)) (D x) := by
      rw [Commute, SemiconjBy, ← map_mul, ← map_mul, hhx]
    exact h1.mul_left (d.commute_fixEmbed_diag hx le_rfl b').inv_left
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [hX] at hg
    have hq : (m⁻¹ * g * m) * (z * P) = (z * P) * (m⁻¹ * g * m) :=
      calc (m⁻¹ * g * m) * (z * P) = m⁻¹ * (g * (m * (z * P) * m⁻¹)) * m := by group
        _ = m⁻¹ * (m * (z * P) * m⁻¹ * g) * m := by rw [hg]
        _ = (z * P) * (m⁻¹ * g * m) := by group
    have hq' : (m⁻¹ * g * m) * P = P * (m⁻¹ * g * m) := by
      refine mul_left_cancel (a := z) ?_
      calc z * ((m⁻¹ * g * m) * P) = (m⁻¹ * g * m) * (z * P) := by
            rw [← mul_assoc z (m⁻¹ * g * m) P, hzG (m⁻¹ * g * m), mul_assoc (m⁻¹ * g * m) z P]
        _ = (z * P) * (m⁻¹ * g * m) := hq
        _ = z * (P * (m⁻¹ * g * m)) := by rw [mul_assoc]
    have hc : Commute (m⁻¹ * g * m) (D x) := hcN _ hq'
    have hgm : g = m * (m⁻¹ * g * m) * m⁻¹ := by group
    rw [hgm]
    exact ((hmx.mul_left hc).mul_left hmx.inv_left).eq
  · have hw1 : weylDisc (d').lie ((g' : ↥(d').G) : (d').ambientˣ) =
        weylDisc (d').lie ((n' : ↥(d').G) : (d').ambientˣ) := by
      have k1 : g' = e' * g'' * e'⁻¹ := by rw [hg'']; group
      have k2 : g'' = b'⁻¹ * ((ac : ↥(d').G) * n') * b'⁻¹⁻¹ := by rw [hn'def]; group
      have hacc : ∀ a : (d').ambient, (((ac : ↥(d').G) : (d').ambientˣ) : (d').ambient) * a =
          a * (((ac : ↥(d').G) : (d').ambientˣ) : (d').ambient) := fun a => by
        rw [hac]; exact (d').scalarPair_commute c₁ c₂ a
      rw [k1, weylDisc_conj, k2, weylDisc_conj, (d').weylDisc_mul_of_central hacc]
    have hw2 : weylDisc d.lie ((D (GSpin.map (d.fixIsoW x) (d').nondeg a' * t * k *
        (GSpin.map (d.fixIsoW x) (d').nondeg a' * t)⁻¹ * scalarGSpin d.QW c) : ↥d.G) :
          d.ambientˣ) = weylDisc d.lie ((D k : ↥d.G) : d.ambientˣ) := by
      have k3 : D (GSpin.map (d.fixIsoW x) (d').nondeg a' * t * k *
          (GSpin.map (d.fixIsoW x) (d').nondeg a' * t)⁻¹ * scalarGSpin d.QW c) =
          D (scalarGSpin d.QW c) * (D (GSpin.map (d.fixIsoW x) (d').nondeg a' * t) * D k *
            (D (GSpin.map (d.fixIsoW x) (d').nondeg a' * t))⁻¹) := by
        rw [map_mul, ← hsG, map_mul, map_mul, map_inv]
      rw [k3, d.weylDisc_mul_of_central h2, weylDisc_conj]
    rw [hX, weylDisc_conj, d.weylDisc_mul_of_central hzc, hwN, hw1, hw2]

/-- **`G_ĝ ⊆ G_x` and `D^G(ĝ) = D^{G'_x}(g') D^G(diag u)` at every `ĝ = ι(g') diag u`,
`g' ∈ ω'`, `u ∈ U ∩ T_x`**, for every descent domain `(ω', U, Ω)` inside suitable neighbourhoods
`N ∋ x`, `N' ∋ 1` (`p`-adic `F`, `x` semisimple, neither `W'_x` nor `V'_x` a hyperbolic plane):
`exists_nhds_hcent_weylDisc_fixEmbed_mul_of_mem` near `(1, x)`, transported by
`hcent_weylDisc_fixEmbed_mul_of_conj`.  Only clause 1 (conjugation invariance of `ω'`) and the
smallness clauses 17–18 of `IsDescentDomain` are used.  This is the form of the transport clause
of `exists_descentDomain` (Thesis Prop 12.1.1(i), (6.5.12)–(6.5.13); BP Astérisque 418,
(11.2.11)–(11.2.12)) at all points of `ω' × (U ∩ T_x)`, not only at `(diag' y', u)`. -/
theorem exists_nhds_hcent_weylDisc_fixEmbed_mul
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (hW' : ¬ IsHypPlane (d').QW) (hV' : ¬ IsHypPlane (d').QV) :
    ∃ N ∈ 𝓝 x, ∃ N' ∈ 𝓝 (1 : ↥(d').G),
      ∀ (ω' : Set ↥(d').G) (U : Set ↥(GSpin d.QW)) (Ω : Set ↥d.G),
        d.IsDescentDomain hx N N' ω' U Ω →
        ∀ g' ∈ ω', ∀ u ∈ U, u ∈ d.torusOf x →
          (∀ g : ↥d.G,
            g * (d.fixEmbed hx g' * d.diag u) = (d.fixEmbed hx g' * d.diag u) * g →
            g * d.diag x = d.diag x * g) ∧
          weylDisc d.lie ((d.fixEmbed hx g' * d.diag u : ↥d.G) : d.ambientˣ) =
            weylDisc (d').lie ((g' : ↥(d').G) : (d').ambientˣ) *
              weylDisc d.lie ((d.diag u : ↥d.G) : d.ambientˣ) := by
  obtain ⟨N, hN, N', hN', hNN⟩ := d.exists_nhds_hcent_weylDisc_fixEmbed_mul_of_mem hx hxss
  refine ⟨N, hN, N', hN', fun ω' U Ω hD g' hg' u hu huT => ?_⟩
  obtain ⟨hω', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h17, h18⟩ := hD
  exact d.hcent_weylDisc_fixEmbed_mul_of_conj hx hxss hW' hV' hNN hω'.2.2.1 h18 huT (h17 u hu) hg'

/-- `IsDescentDomain` is monotone in the neighbourhoods `N`, `N'` (they enter only through the
smallness clauses). -/
theorem IsDescentDomain.mono {N N₂ : Set ↥(GSpin d.QW)} {N' N'₂ : Set ↥(d').G}
    {ω' : Set ↥(d').G} {U : Set ↥(GSpin d.QW)} {Ω : Set ↥d.G}
    (h : d.IsDescentDomain hx N N' ω' U Ω) (hN : N ⊆ N₂) (hN' : N' ⊆ N'₂) :
    d.IsDescentDomain hx N₂ N'₂ ω' U Ω := by
  unfold IsDescentDomain at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    fun u hu => ?_, fun z hz => ?_⟩
  · obtain ⟨g, k, c, e1, hk, e2, e3, e4⟩ := h17 u hu
    exact ⟨g, k, c, e1, hN hk, e2, e3, e4⟩
  · obtain ⟨a, b, hab⟩ := h18 z hz
    exact ⟨a, b, hN' hab⟩


/-! ## 2. Descent of quasi-characters -/

/-- **A local expansion of `θ'_u = 1_{ω'} θ(ι(·) diag u)` at every semisimple `h' ∈ ω'`**
(Thesis §4.1.1 and Prop 12.1.1; BP Astérisque 418, Prop 4.1.1(vi), p. 75, and
Prop 11.2.1): `ĝ = ι(h') diag u` is semisimple (`isSS_fixEmbed_mul`), `θ` has an expansion at
`ĝ`, and
`hasGermExpansion_fixEmbed_mul` with the bijection of `exists_nilOrbitEquiv_fixEmbed_mul`
transports it. -/
theorem exists_hasGermExpansion_fixEmbed_mul (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {θ : ↥d.G → ℂ} (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ)
    {ω' : Set ↥(d').G} (hω' : IsOpen ω') (h' : ↥(d').G) (hh'ω : h' ∈ ω')
    {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x)
    (huΓ : d.IsGammaElt u)
    (hcent : ∀ g : ↥d.G, g * (d.fixEmbed hx h' * d.diag u) = (d.fixEmbed hx h' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient)) :
    ∃ c, HasGermExpansion (d').G (d').lie (d').bilin ψ
      (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag u)) h' c := by
  have hh := d.exists_nilOrbitEquiv_fixEmbed_mul hx ψ hxss h' hu hfu huΓ hcent hss
  obtain ⟨E, -, -, hE⟩ := hh
  obtain ⟨c, hc⟩ := hθ.2 _ (d.isSS_fixEmbed_mul hx h' hfu huΓ hss)
  have key := d.hasGermExpansion_fixEmbed_mul (θ := θ) hx ψ ω' hω' h' hh'ω hfu
  exact ⟨c ∘ E.symm, key E (fun O _ hY' hr => hE O hY' hr)
    (fun hr => d.isRegularSS_lieCentralizer_fixAmb hx _ hu hfu huΓ hcent hr) hc⟩

/-- **Descent of quasi-characters** (Thesis §4.1.1, the proposition recalled from BP
Prop 4.1.1, item (vi), and its use in Prop 12.1.1, (12.1.6); BP Astérisque 418, §4.1, Prop
4.1.1(vi), p. 75, and Prop 11.2.1, p. 242): let `x`
be semisimple, neither `W'_x` nor `V'_x` a hyperbolic plane, `θ ∈ QC(G(F), χ⁻¹)`, `b ∈ Γ(G,H) ∩ T_x`
with `W'_b = W'_x`, and `ω' ⊆ G'_x(F)` an invariant clopen set with `G_{ι(g') diag b} ⊆ G_x` for all
`g' ∈ ω'`. Then `θ'_b = 1_{ω'} θ(ι(·) diag b) ∈ QC(G'_x(F), χ'⁻¹)`, `χ' = χ ∘ ι` on `A_{G'_x}(F)`.
Invariance on `G'_{x,reg}(F)`: `ι(g') diag b` is regular for regular `g' ∈ ω'`
(`isRegularSS_fixEmbed_mul`) and `ι(k')` commutes with `diag b`; equivariance:
`mul_fixEmbed_of_mem_QC`; expansions: `exists_hasGermExpansion_fixEmbed_mul` on `ω'`, the zero
expansion off the closed set `ω'`. Here `θ'_b` is `θ` restricted along `g' ↦ ι(g') diag b` without
the factor `(η_x^G)^{1/2}` of BP §3.2, as in `germ_fixEmbed_mul_diag`. -/
theorem descended_mem_QC
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (hW' : ¬ IsHypPlane (d').QW) (hV' : ¬ IsHypPlane (d').QV)
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    {ω' : Set ↥(d').G} (hω' : IsInvariantClopen (d') ω')
    {b : ↥(GSpin d.QW)} (hbT : b ∈ d.torusOf x) (hfb : fixedSub b = fixedSub x)
    (hbΓ : d.IsGammaElt b)
    (hcent : ∀ g' ∈ ω', ∀ g : ↥d.G,
      g * (d.fixEmbed hx g' * d.diag b) = (d.fixEmbed hx g' * d.diag b) * g →
      g * d.diag x = d.diag x * g) :
    (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag b)) ∈
      QC (d') (χ.restrictFix hx hW' hV') := by
  obtain ⟨hωo, hωc, hωconj, hωA⟩ := hω'
  have hreg : ∀ g' ∈ ω', g' ∈ regularSet (d').G (d').lie →
      d.fixEmbed hx g' * d.diag b ∈ regularSet d.G d.lie := fun g' hg' hr =>
    d.isRegularSS_fixEmbed_mul hx g' hbT hfb hbΓ (hcent g' hg') hr
  refine ⟨fun ψ => ⟨fun k y hy => ?_, fun h' hss => ?_⟩, fun a g hg => ?_⟩
  · by_cases hyω : y ∈ ω'
    · rw [Set.indicator_of_mem (hωconj k y hyω), Set.indicator_of_mem hyω]
      have hc := d.commute_fixEmbed_diag hx hfb.ge k⁻¹
      have e : d.fixEmbed hx (k * y * k⁻¹) * d.diag b =
          d.fixEmbed hx k * (d.fixEmbed hx y * d.diag b) * (d.fixEmbed hx k)⁻¹ := by
        rw [map_mul, map_mul, mul_assoc, hc.eq, ← map_inv]
        group
      rw [e]
      exact (hθ.1 ψ).1 _ _ (hreg y hyω hy)
    · have hn : k * y * k⁻¹ ∉ ω' := fun h => hyω (by
        have := hωconj k⁻¹ _ h
        rwa [inv_inv, show k⁻¹ * (k * y * k⁻¹) * k = y by group] at this)
      rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hyω]
  · by_cases hh : h' ∈ ω'
    · exact d.exists_hasGermExpansion_fixEmbed_mul hx ψ hxss (hθ.1 ψ) hωo h' hh hbT hfb hbΓ
        (hcent h' hh) hss
    · exact ⟨0, hasGermExpansion_zero_of_notMem_isClosed hωc
        (fun g hg => Set.indicator_of_notMem hg _) hh⟩
  · by_cases hgω : g ∈ ω'
    · rw [Set.indicator_of_mem (hωA a g hgω), Set.indicator_of_mem hgω]
      exact mul_fixEmbed_of_mem_QC d hx hW' hV' hθ _ a g (hreg g hgω hg)
    · have hn : (a : ↥(d').G) * g ∉ ω' := fun h => hgω (by
        have := hωA a⁻¹ _ h
        rwa [Subgroup.coe_inv, inv_mul_cancel_left] at this)
      rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hgω, mul_zero]

end GGPData

end GSpinGGP
