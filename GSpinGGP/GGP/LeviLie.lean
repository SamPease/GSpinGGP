/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LeviEmbeddingTopology
import GSpinGGP.Foundations.WeylDiscAlgHom

/-!
# The Lie algebra of a flag Levi subgroup and its Weyl discriminant

For a flag Levi datum `L` of `G = GSpin(W) × GSpin(V)` (`GGPData.FlagLeviDatum`), with Levi subgroup
`M = M_{F_W} × M_{F_V}` (`flagLeviG`; Thesis §5.1.2; Beuzart-Plessis, Astérisque 418, §1.1).

## Main definitions

* `flagLeviLie Q b wt`: the Lie algebra of `flagLevi b wt`, the `X ∈ gspin(V)` whose image `adV X`
  in `so(V)` commutes with every weight projection of the splitting `(b, wt)`.
* `GGPData.FlagLeviDatum.lie`: `𝔩 = Lie(M)`, the product of the two factors, inside `𝔤 = d.lie`.
* `GGPData.FlagLeviDatum.Mamb`: `M` as a subgroup of the units of `C(W) × C(V)`.

## Main results

* `GGPData.FlagLeviDatum.conj_mem_lie`, `weylDisc_lie_conj`: `𝔩` is `M`-stable and
  `D^L := weylDisc 𝔩` is invariant under conjugation by `M`.
* `map_mem_flagLeviLie`, `exists_commute_map_sub`, `eq_algebraMap_of_commute_map_ι`: for a splitting
  whose weight-zero space is the image of `j`, `Lie(M) = 𝔠 + C(j)(gspin(W̃))` with `𝔠` commuting
  with `C(j)(C(W̃))`, the two meeting in the scalars.
* `GGPData.FlagLeviDatum.weylDisc_lie_pair_map` (and `_swap`): `D^L(ι g) = D^{G̃}(g)` for every
  `g ∈ G̃(F)`, on a Levi datum whose weight-zero spaces are the images of the embeddings of `ι`
  (such a datum exists: `GGPData.exists_flagLeviDatum_wtSpan_zero`);
  `GGPData.IsLeviEmbedding.exists_flagLeviDatum_weylDisc` packages this for a Levi embedding.
  No regularity is assumed: in Waldspurger's induced-germ formula (arXiv 0904.0314, §2.3, Lemme
  (ii)) `D^M(x′)` is taken at points `x′ ∈ M(F)` conjugate to `x` that need not be regular in `M`,
  i.e. on `𝔪/𝔪_{x′}`, which is what the trailing coefficient in `weylDisc` computes.
-/

open Module CliffordAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GSpinGGP

section FlagLeviLie

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
variable {κ : Type*}

variable (Q) in
/-- **The Lie algebra of the Levi subgroup `flagLevi b wt`**: the `X ∈ gspin(V)` whose image
`adV X ∈ so(V)` commutes with every weight projection `wtProj b wt w`, i.e. preserves each weight
space of the splitting (the differential of the condition defining `flagLevi`).  It contains the
scalars. -/
def flagLeviLie (b : Basis κ K V) (wt : κ → ℤ) : LieSubalgebra K (CliffordAlgebra Q) where
  carrier := {X | X ∈ gspin Q ∧ ∀ w : ℤ, adV Q X ∘ₗ wtProj b wt w = wtProj b wt w ∘ₗ adV Q X}
  add_mem' := fun {X Y} hX hY => ⟨(gspin Q).add_mem hX.1 hY.1, fun w => by
    rw [map_add, LinearMap.add_comp, LinearMap.comp_add, hX.2 w, hY.2 w]⟩
  zero_mem' := ⟨(gspin Q).zero_mem, fun w => by simp⟩
  smul_mem' := fun c {X} hX => ⟨(gspin Q).smul_mem c hX.1, fun w => by
    rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, hX.2 w]⟩
  lie_mem' := fun {X Y} hX hY => by
    refine ⟨(gspin Q).lie_mem hX.1 hY.1, fun w => ?_⟩
    have hA : Commute (adV Q X) (wtProj b wt w) := hX.2 w
    have hB : Commute (adV Q Y) (wtProj b wt w) := hY.2 w
    rw [Ring.lie_def, adV_commutator hX.1 hY.1]
    exact ((hA.mul_left hB).sub_left (hB.mul_left hA)).eq

theorem mem_flagLeviLie {b : Basis κ K V} {wt : κ → ℤ} {X : CliffordAlgebra Q} :
    X ∈ flagLeviLie Q b wt ↔
      X ∈ gspin Q ∧ ∀ w : ℤ, adV Q X ∘ₗ wtProj b wt w = wtProj b wt w ∘ₗ adV Q X :=
  Iff.rfl

/-- `flagLeviLie` is stable under conjugation by `flagLevi`. -/
theorem conj_mem_flagLeviLie {b : Basis κ K V} {wt : κ → ℤ} {g : GSpin Q}
    (hg : g ∈ flagLevi (Q := Q) b wt) {X : CliffordAlgebra Q} (hX : X ∈ flagLeviLie Q b wt) :
    ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * X *
      (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈
        flagLeviLie Q b wt := by
  refine ⟨conj_mem_gspin Q g hX.1, fun w => ?_⟩
  have hS : Commute (specP Q g : Module.End K V) (wtProj b wt w) := hg w
  have hS' : Commute (specP Q g⁻¹ : Module.End K V) (wtProj b wt w) :=
    (flagLevi (Q := Q) b wt).inv_mem hg w
  have hA : Commute (adV Q X) (wtProj b wt w) := hX.2 w
  have he : adV Q (((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * X *
      (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) =
      (specP Q g : Module.End K V) * adV Q X * (specP Q g⁻¹ : Module.End K V) :=
    LinearMap.ext fun v => adV_conj g hX.1 v
  rw [he]
  exact ((hS.mul_left hA).mul_left hS').eq

variable {V' : Type*} [AddCommGroup V'] [Module K V'] [Module.Finite K V']
  {Q' : QuadraticForm K V'}

omit [Module.Finite K V'] in
/-- `[C(j) Z, ι(j w + u)] = ι(j [Z, w])` for `Z ∈ gspin(V')` and `u ⊥ j(V')`. -/
theorem map_mul_ι_sub_ι_mul (j : Q' →qᵢ Q) {Z : CliffordAlgebra Q'} (hZ : Z ∈ gspin Q') (w : V')
    {u : V} (hu : ∀ w', QuadraticMap.polar Q (j w') u = 0) :
    CliffordAlgebra.map j Z * ι Q (j w + u) - ι Q (j w + u) * CliffordAlgebra.map j Z =
      ι Q (j (adV Q' Z w)) := by
  have h0 : Z ∈ evenOdd Q' 0 := by rw [← even_toSubmodule]; exact hZ.1
  have hc := map_even_commute_ι j h0 hu
  rw [map_add, mul_add, add_mul, hc, add_sub_add_right_eq_sub, ← CliffordAlgebra.map_apply_ι,
    ← map_mul, ← map_mul, ← map_sub, ← ι_adV hZ, CliffordAlgebra.map_apply_ι]

/-- `C(j)` maps `gspin(V')` into `gspin(V)`. -/
theorem map_mem_gspin_of_isNondeg (j : Q' →qᵢ Q) (hQ' : IsNondeg Q') {Z : CliffordAlgebra Q'}
    (hZ : Z ∈ gspin Q') : CliffordAlgebra.map j Z ∈ gspin Q := by
  refine ⟨?_, fun v => ?_⟩
  · have h0 : Z ∈ evenOdd Q' 0 := by rw [← even_toSubmodule]; exact hZ.1
    rw [← Subalgebra.mem_toSubmodule, even_toSubmodule]
    exact CliffordAlgebra.map_mem_even j h0
  · obtain ⟨w, u, rfl, hu⟩ := exists_orthogonal_decomp j hQ' v
    exact ⟨j (adV Q' Z w), by rw [Ring.lie_def, map_mul_ι_sub_ι_mul j hZ w hu]⟩

omit [Module.Finite K V'] in
/-- `adV (C(j) Z) (j w + u) = j (adV Z w)` for `u ⊥ j(V')`. -/
theorem adV_map_apply (j : Q' →qᵢ Q) {Z : CliffordAlgebra Q'} (hZ : Z ∈ gspin Q') (w : V')
    {u : V} (hu : ∀ w', QuadraticMap.polar Q (j w') u = 0) :
    adV Q (CliffordAlgebra.map j Z) (j w + u) = j (adV Q' Z w) := by
  rw [adV_apply, map_mul_ι_sub_ι_mul j hZ w hu, ιInv_ι]

/-- **`gspin(W̃) ⊆ Lie(M)`**: for a splitting whose weight-zero space is the image of `j`, the
image of `gspin(V')` under `C(j)` lies in `flagLeviLie`. -/
theorem map_mem_flagLeviLie (j : Q' →qᵢ Q) (hQ' : IsNondeg Q') (b : Basis κ K V) (wt : κ → ℤ)
    (horth : ∀ i k, wt i + wt k ≠ 0 → bform Q (b i) (b k) = 0)
    (h0 : wtSpan b wt 0 = LinearMap.range j.toLinearMap) {Z : CliffordAlgebra Q'}
    (hZ : Z ∈ gspin Q') : CliffordAlgebra.map j Z ∈ flagLeviLie Q b wt := by
  classical
  refine ⟨map_mem_gspin_of_isNondeg j hQ' hZ, fun w => b.ext fun k => ?_⟩
  set A := adV Q (CliffordAlgebra.map j Z) with hAdef
  have hA0 : ∀ u, (∀ w', QuadraticMap.polar Q (j w') u = 0) → A u = 0 := fun u hu => by
    have := adV_map_apply j hZ 0 hu
    rwa [map_zero, zero_add, map_zero, map_zero] at this
  have hAj : ∀ x, A (j x) = j (adV Q' Z x) := fun x => by
    have := adV_map_apply j hZ x (u := 0) fun w' => by simp
    rwa [add_zero] at this
  simp only [LinearMap.comp_apply, wtProj_basis]
  by_cases hk : wt k = 0
  · have hbk : b k ∈ LinearMap.range j.toLinearMap := by
      rw [← h0]; exact Submodule.subset_span ⟨k, hk, rfl⟩
    obtain ⟨x, hx⟩ := hbk
    have hAk : A (b k) ∈ wtSpan b wt 0 := by
      rw [h0, ← hx]
      change A (j x) ∈ _
      rw [hAj]; exact ⟨_, rfl⟩
    rw [wtProj_apply_of_mem_wtSpan hAk, hk]
    split_ifs <;> simp
  · have hperp : ∀ v ∈ wtSpan b wt 0, bform Q v (b k) = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, hi, rfl⟩ := hx
        exact horth i k (by rw [show wt i = 0 from hi, zero_add]; exact hk)
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul c x _ hx => simp [hx]
    have hbk0 : A (b k) = 0 := hA0 _ fun w' => by
      rw [polar_eq_two_mul_bform, hperp _ (h0 ▸ ⟨w', rfl⟩), mul_zero]
    rw [hbk0, map_zero]
    split_ifs <;> simp [hbk0]

/-- **`X = C + C(j) Y` when `ad_V X` preserves `j(V')`**: for `X ∈ gspin(V)` whose action `ad_V X`
on `V` preserves the image of an isometric embedding `j : V' → V` (`V'` nondegenerate), there is
`Y ∈ gspin(V')` with `X − C(j) Y` commuting with the image of `C(j)`. -/
theorem exists_commute_map_sub_of_adV_mem_range (j : Q' →qᵢ Q) (hQ' : IsNondeg Q')
    {X : CliffordAlgebra Q} (hX : X ∈ gspin Q)
    (hAR : ∀ v ∈ LinearMap.range j.toLinearMap, adV Q X v ∈ LinearMap.range j.toLinearMap) :
    ∃ Y ∈ gspin Q', ∀ z, Commute (X - CliffordAlgebra.map j Y) (CliffordAlgebra.map j z) := by
  set A := adV Q X with hAdef
  have hjinj : Function.Injective j := injective_of_isNondeg j hQ'
  let e : V' ≃ₗ[K] LinearMap.range j.toLinearMap := LinearEquiv.ofInjective j.toLinearMap hjinj
  have he : ∀ x, (e x : V) = j x := fun x => rfl
  let A' : V' →ₗ[K] V' := e.symm.toLinearMap ∘ₗ A.restrict hAR ∘ₗ e.toLinearMap
  have hA' : ∀ x, j (A' x) = A (j x) := fun x => by
    rw [← he]; simp [A']; rfl
  have hskew : ∀ u w, bform Q' (A' u) w = -bform Q' u (A' w) := fun u w => by
    rw [← bform_isometry j, ← bform_isometry j u, hA', hA']
    exact bform_adV hX _ _
  obtain ⟨Y, hY, hYA⟩ := exists_mem_gspin_adV_eq hQ' A' hskew
  refine ⟨Y, hY, fun z => ?_⟩
  have hC : X - CliffordAlgebra.map j Y ∈ gspin Q :=
    (gspin Q).sub_mem hX (map_mem_gspin_of_isNondeg j hQ' hY)
  have hCι : ∀ x, Commute (X - CliffordAlgebra.map j Y) (ι Q (j x)) := fun x => by
    have hadV : adV Q (X - CliffordAlgebra.map j Y) (j x) = 0 := by
      have := adV_map_apply j hY x (u := 0) fun w' => by simp
      rw [add_zero] at this
      rw [map_sub, LinearMap.sub_apply, this, hYA, hA', sub_self]
    have := ι_adV hC (j x)
    rw [hadV, map_zero] at this
    exact sub_eq_zero.mp this.symm
  induction z using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes r _ |>.symm
  | ι x => rw [CliffordAlgebra.map_apply_ι]; exact hCι x
  | mul a c ha hc => rw [map_mul]; exact ha.mul_right hc
  | add a c ha hc => rw [map_add]; exact ha.add_right hc

/-- **`Lie(M) = 𝔠 + C(j)(gspin(W̃))`**: every `X ∈ flagLeviLie` is `C + C(j) Y` with `Y ∈ gspin(V')`
and `C` commuting with the image of `C(j)` (the `GL`-part together with the centre). -/
theorem exists_commute_map_sub (j : Q' →qᵢ Q) (hQ' : IsNondeg Q') (b : Basis κ K V)
    (wt : κ → ℤ) (h0 : wtSpan b wt 0 = LinearMap.range j.toLinearMap)
    {X : CliffordAlgebra Q} (hX : X ∈ flagLeviLie Q b wt) :
    ∃ Y ∈ gspin Q', ∀ z, Commute (X - CliffordAlgebra.map j Y) (CliffordAlgebra.map j z) := by
  have hRmem : ∀ v, v ∈ LinearMap.range j.toLinearMap ↔ wtProj b wt 0 v = v := fun v => by
    rw [← h0, ← isHomog_iff_mem_wtSpan, isHomog_iff_wtProj]
  refine exists_commute_map_sub_of_adV_mem_range j hQ' hX.1 fun v hv => ?_
  rw [hRmem] at hv ⊢
  have := congr($(hX.2 0) v)
  simp only [LinearMap.comp_apply] at this
  rw [← this, hv]

/-- **`𝔠 ∩ C(j)(gspin(V')) = K`**: an element of `C(j)(gspin(V'))` commuting with `ι(j(V'))` (in
particular one commuting with all of `C(j)(C(V'))`, as the `𝔠`-part in `exists_commute_map_sub`
does) is a scalar; so the decomposition `X = C + C(j) Y` of `exists_commute_map_sub` is unique up
to a scalar. -/
theorem eq_algebraMap_of_commute_map_ι (j : Q' →qᵢ Q) (hQ' : IsNondeg Q') {Y : CliffordAlgebra Q'}
    (hY : Y ∈ gspin Q') (h : ∀ w, Commute (CliffordAlgebra.map j Y) (ι Q (j w))) :
    ∃ r : K, Y = algebraMap K _ r := by
  have hinj := map_injective_of_injective j (injective_of_isNondeg j hQ')
  refine eq_algebraMap_of_commute_ι hQ' (by rw [← even_toSubmodule]; exact hY.1) fun w => hinj ?_
  rw [map_mul, map_mul, CliffordAlgebra.map_apply_ι]
  exact (h w).eq.symm

end FlagLeviLie

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

namespace FlagLeviDatum

variable (L : d.FlagLeviDatum)

/-- **The Lie algebra `𝔩` of the Levi subgroup `M = M_{F_W} × M_{F_V}`** of a flag Levi datum:
the `X = (X_W, X_V) ∈ 𝔤 = gspin(W) × gspin(V)` with `X_W ∈ flagLeviLie b_W wt_W` and
`X_V ∈ flagLeviLie b_V wt_V`, i.e. the weight-zero part of `𝔤` for the two gradings. -/
def lie : LieSubalgebra F d.ambient where
  carrier := {X | X.1 ∈ flagLeviLie d.QW L.bW L.wtW ∧ X.2 ∈ flagLeviLie d.QV L.bV L.wtV}
  add_mem' := fun hX hY => ⟨add_mem hX.1 hY.1, add_mem hX.2 hY.2⟩
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  smul_mem' := fun c _ hX => ⟨(flagLeviLie _ _ _).smul_mem c hX.1,
    (flagLeviLie _ _ _).smul_mem c hX.2⟩
  lie_mem' := fun {X Y} hX hY => by
    refine ⟨?_, ?_⟩
    · have := (flagLeviLie d.QW L.bW L.wtW).lie_mem hX.1 hY.1
      simpa [Ring.lie_def] using this
    · have := (flagLeviLie d.QV L.bV L.wtV).lie_mem hX.2 hY.2
      simpa [Ring.lie_def] using this

/-- `𝔩 ⊆ 𝔤`. -/
theorem lie_le : L.lie ≤ d.lie := fun _ hX => ⟨hX.1.1, hX.2.1⟩

/-- **The Levi subgroup `M` as a subgroup of the units of `C(W) × C(V)`** (the image of
`M = flagLeviG ≤ G` under `G ≤ (C(W) × C(V))ˣ`). -/
def Mamb : Subgroup d.ambientˣ := L.M.map d.G.subtype

/-- `M` is closed in the units of `C(W) × C(V)`: `M` is closed in `G` (`isLevi`) and `G` is closed
(`isClosed_G`). -/
theorem isClosed_Mamb : IsClosed (L.Mamb : Set d.ambientˣ) := by
  have h : (L.Mamb : Set d.ambientˣ) = Subtype.val '' (L.M : Set ↥d.G) := by
    ext x; simp [Mamb]
  rw [h]
  exact d.isClosed_G.isClosedEmbedding_subtypeVal.isClosedMap _ L.isLevi.isClosed

/-- `M(F)` is locally compact (a closed subgroup of `(C(W) × C(V))ˣ`). -/
instance locallyCompactSpace_Mamb : LocallyCompactSpace ↥L.Mamb :=
  subgroup_locallyCompactSpace_of_isClosed F d.ambient L.Mamb L.isClosed_Mamb

/-- `𝔩` is stable under conjugation by `M`. -/
theorem conj_mem_lie {m : d.ambientˣ} (hm : m ∈ L.Mamb) {X : d.ambient} (hX : X ∈ L.lie) :
    (m : d.ambient) * X * ((m⁻¹ : d.ambientˣ) : d.ambient) ∈ L.lie := by
  obtain ⟨g, hg, rfl⟩ := hm
  exact ⟨conj_mem_flagLeviLie hg.1 hX.1, conj_mem_flagLeviLie hg.2 hX.2⟩

/-- **`D^L` is invariant under conjugation by `M`**. -/
theorem weylDisc_lie_conj {m : d.ambientˣ} (hm : m ∈ L.Mamb) (x : d.ambientˣ) :
    weylDisc L.lie (m * x * m⁻¹) = weylDisc L.lie x := by
  refine weylDisc_units_conj L.lie m (le_antisymm ?_ fun X hX => ?_) x
  · rintro _ ⟨X, hX, rfl⟩
    exact L.conj_mem_lie hm hX
  · refine ⟨_, L.conj_mem_lie (L.Mamb.inv_mem hm) hX, ?_⟩
    change (m : d.ambient) * (((m⁻¹ : d.ambientˣ) : d.ambient) * X * ((m⁻¹⁻¹ : d.ambientˣ) :
      d.ambient)) * ((m⁻¹ : d.ambientˣ) : d.ambient) = X
    simp [mul_assoc]

end FlagLeviDatum

/-- **A flag Levi datum compatible with two isometric embeddings**: for isometric embeddings `jW`,
`jV` orthogonal to the flag tops, of complementary dimensions (the data of a Levi embedding), there
is a flag Levi datum with the given flags whose weight-zero spaces are `im jW`, `im jV`
(`exists_flagSplitting_wtSpan_zero_range`). -/
theorem exists_flagLeviDatum_wtSpan_zero {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {XW XV : Type} [AddCommGroup XW] [Module F XW] [FiniteDimensional F XW]
    [AddCommGroup XV] [Module F XV] [FiniteDimensional F XV]
    {QXW : QuadraticForm F XW} {QXV : QuadraticForm F XV} (hXW : IsNondeg QXW) (hXV : IsNondeg QXV)
    (jW : QXW →qᵢ d.QW) (jV : QXV →qᵢ d.QV)
    (hjW : ∀ x, ∀ z ∈ FW.top, QuadraticMap.polar d.QW (jW x) z = 0)
    (hjV : ∀ y, ∀ z ∈ FV.top, QuadraticMap.polar d.QV (jV y) z = 0)
    (hdW : finrank F XW + 2 * finrank F FW.top = d.m)
    (hdV : finrank F XV + 2 * finrank F FV.top = d.m + 2 * d.r + 1) :
    ∃ L : d.FlagLeviDatum, L.FW = FW ∧ L.FV = FV ∧
      wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap ∧
      wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap := by
  obtain ⟨ιW, _, _, bW, wtW, hsW, hW0⟩ := exists_flagSplitting_wtSpan_zero_range d.nondeg hXW FW
    jW hjW (by rw [finrank_fin_fun]; exact hdW)
  obtain ⟨ιV, _, _, bV, wtV, hsV, hV0⟩ := exists_flagSplitting_wtSpan_zero_range d.nondeg_QV hXV
    FV jV hjV (by rw [finrank_prod, finrank_fin_fun, finrank_fin_fun]; omega)
  exact ⟨⟨FW, FV, ιW, ιV, bW, wtW, bV, wtV, hsW, hsV⟩, rfl, rfl, hW0, hV0⟩

/-- **`D^L(ι g) = D^{G̃}(g)`, direct Levi embedding**: for isometric embeddings
`jW : d'.W → W`, `jV : d'.V → V` and a flag Levi datum `L` whose weight-zero spaces are `im jW`,
`im jV`, and every `g ∈ G̃(F)`, the discriminant of `𝔩` at `(C(jW) g_W, C(jV) g_V) ∈ M` equals the
discriminant of `𝔤̃` at `g` (Waldspurger, arXiv 0904.0314, §2.3: `D^M` at a point of `M` that need
not be regular in `M`).  `𝔩 = 𝔠 + C(j)(𝔤̃)` with `𝔠` commuting with `C(j)(C(W̃) × C(Ṽ))`
(`exists_commute_map_sub`), so `1 − Ad` vanishes on `𝔩/C(j)(𝔤̃)` (`weylDisc_algHom_eq`). -/
theorem FlagLeviDatum.weylDisc_lie_pair_map (L : d.FlagLeviDatum) {d' : GGPData F}
    (jW : d'.QW →qᵢ d.QW) (jV : d'.QV →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap) (g : ↥d'.G) :
    weylDisc L.lie ((d.pair (GSpin.map jW d'.nondeg (d'.fst g),
      GSpin.map jV d'.nondeg_QV (d'.snd g)) : ↥d.G) : d.ambientˣ) =
      weylDisc d'.lie (g : d'.ambientˣ) := by
  let Φ : d'.ambient →ₐ[F] d.ambient :=
    ((CliffordAlgebra.map jW).comp (AlgHom.fst F _ _)).prod
      ((CliffordAlgebra.map jV).comp (AlgHom.snd F _ _))
  have hΦi : Function.Injective Φ := fun a c h =>
    Prod.ext (map_injective_of_injective jW (injective_of_isNondeg jW d'.nondeg) congr($h.1))
      (map_injective_of_injective jV (injective_of_isNondeg jV d'.nondeg_QV) congr($h.2))
  have he : ((d.pair (GSpin.map jW d'.nondeg (d'.fst g),
      GSpin.map jV d'.nondeg_QV (d'.snd g)) : ↥d.G) : d.ambientˣ) =
      Units.map Φ.toMonoidHom (g : d'.ambientˣ) := Units.ext rfl
  rw [he]
  refine weylDisc_algHom_eq Φ hΦi d'.lie L.lie _ (fun Y hY => d'.conj_mem_lie g hY)
    (fun Y hY => ⟨map_mem_flagLeviLie jW d'.nondeg L.bW L.wtW L.hsW.orth hW0 hY.1,
      map_mem_flagLeviLie jV d'.nondeg_QV L.bV L.wtV L.hsV.orth hV0 hY.2⟩) fun X hX => ?_
  obtain ⟨YW, hYW, hcW⟩ := exists_commute_map_sub jW d'.nondeg L.bW L.wtW hW0 hX.1
  obtain ⟨YV, hYV, hcV⟩ := exists_commute_map_sub jV d'.nondeg_QV L.bV L.wtV hV0 hX.2
  exact ⟨(YW, YV), ⟨hYW, hYV⟩, Prod.ext (hcW _).eq.symm (hcV _).eq.symm⟩

/-- **`D^L(ι g) = D^{G̃}(g)`, swapped Levi embedding** (`jW : d'.V → W`, `jV : d'.W → V`; the second
disjunct of `IsLeviEmbedding`). -/
theorem FlagLeviDatum.weylDisc_lie_pair_map_swap (L : d.FlagLeviDatum) {d' : GGPData F}
    (jW : d'.QV →qᵢ d.QW) (jV : d'.QW →qᵢ d.QV)
    (hW0 : wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap)
    (hV0 : wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap) (g : ↥d'.G) :
    weylDisc L.lie ((d.pair (GSpin.map jW d'.nondeg_QV (d'.snd g),
      GSpin.map jV d'.nondeg (d'.fst g)) : ↥d.G) : d.ambientˣ) =
      weylDisc d'.lie (g : d'.ambientˣ) := by
  let Φ : d'.ambient →ₐ[F] d.ambient :=
    ((CliffordAlgebra.map jW).comp (AlgHom.snd F _ _)).prod
      ((CliffordAlgebra.map jV).comp (AlgHom.fst F _ _))
  have hΦi : Function.Injective Φ := fun a c h =>
    Prod.ext (map_injective_of_injective jV (injective_of_isNondeg jV d'.nondeg) congr($h.2))
      (map_injective_of_injective jW (injective_of_isNondeg jW d'.nondeg_QV) congr($h.1))
  have he : ((d.pair (GSpin.map jW d'.nondeg_QV (d'.snd g),
      GSpin.map jV d'.nondeg (d'.fst g)) : ↥d.G) : d.ambientˣ) =
      Units.map Φ.toMonoidHom (g : d'.ambientˣ) := Units.ext rfl
  rw [he]
  refine weylDisc_algHom_eq Φ hΦi d'.lie L.lie _ (fun Y hY => d'.conj_mem_lie g hY)
    (fun Y hY => ⟨map_mem_flagLeviLie jW d'.nondeg_QV L.bW L.wtW L.hsW.orth hW0 hY.2,
      map_mem_flagLeviLie jV d'.nondeg L.bV L.wtV L.hsV.orth hV0 hY.1⟩) fun X hX => ?_
  obtain ⟨YW, hYW, hcW⟩ := exists_commute_map_sub jW d'.nondeg_QV L.bW L.wtW hW0 hX.1
  obtain ⟨YV, hYV, hcV⟩ := exists_commute_map_sub jV d'.nondeg L.bV L.wtV hV0 hX.2
  exact ⟨(YV, YW), ⟨hYV, hYW⟩, Prod.ext (hcW _).eq.symm (hcV _).eq.symm⟩

/-- **`D^L(ι g) = D^{G̃}(g)`** (an ingredient of Thesis Lemma 7.3.1; Waldspurger, arXiv 0904.0314,
§2.3, Lemme (ii)): for a Levi embedding `ι`, there is a flag Levi datum with the given flags such
that, for every `g ∈ G̃(F)`, `ι g` is the class of some `p ∈ M ⊆ P` with `D^L(p) = D^{G̃}(g)`.  No regularity is
needed: `Ad p` is trivial on the `GL`-part of `𝔩`, whose directions lie in the kernel of `1 − Ad p`.
(`weylDisc_lie_pair_map` and `_swap` give the same with `L` and `p` explicit; prefer them when
the splitting must be shared with other statements.  For a splitting other than the one chosen
here one would need the invariance of `D^L` under conjugation by the unipotent radical, which is
not proved.) -/
theorem IsLeviEmbedding.exists_flagLeviDatum_weylDisc {FW : IsotropicFlag d.QW}
    {FV : IsotropicFlag d.QV} {d' : GGPData F} {ι : ↥d'.G →* d.LeviQuot FW FV}
    (hι : d.IsLeviEmbedding FW FV d' ι) :
    ∃ L : d.FlagLeviDatum, L.FW = FW ∧ L.FV = FV ∧ ∀ g : ↥d'.G, ∃ p : ↥(d.whittB FW FV),
      (p : ↥d.G) ∈ L.M ∧ ι g = QuotientGroup.mk p ∧
      weylDisc L.lie ((p : ↥d.G) : d.ambientˣ) = weylDisc d'.lie (g : d'.ambientˣ) := by
  have fW : finrank F (Fin d'.m → F) = d'.m := finrank_fin_fun F
  have fV : finrank F d'.V = d'.m + (2 * d'.r + 1) := by
    rw [finrank_prod, finrank_fin_fun, finrank_fin_fun]
  rcases hι with ⟨jW, jV, hjW, hjV, hdW, hdV, hg⟩ | ⟨jW, jV, hjW, hjV, hdW, hdV, hg⟩
  · obtain ⟨L, rfl, rfl, hW0, hV0⟩ := exists_flagLeviDatum_wtSpan_zero d'.nondeg d'.nondeg_QV
      jW jV hjW hjV (by omega) (by omega)
    refine ⟨L, rfl, rfl, fun g => ?_⟩
    obtain ⟨p, hp, hιg⟩ := hg g
    refine ⟨p, ?_, hιg, ?_⟩
    · rw [hp]
      exact ⟨GSpin.map_mem_flagLevi jW d'.nondeg L.bW L.wtW L.hsW.orth hW0 _,
        GSpin.map_mem_flagLevi jV d'.nondeg_QV L.bV L.wtV L.hsV.orth hV0 _⟩
    · rw [hp]
      exact L.weylDisc_lie_pair_map jW jV hW0 hV0 g
  · obtain ⟨L, rfl, rfl, hW0, hV0⟩ := exists_flagLeviDatum_wtSpan_zero d'.nondeg_QV d'.nondeg
      jW jV hjW hjV (by omega) (by omega)
    refine ⟨L, rfl, rfl, fun g => ?_⟩
    obtain ⟨p, hp, hιg⟩ := hg g
    refine ⟨p, ?_, hιg, ?_⟩
    · rw [hp]
      exact ⟨GSpin.map_mem_flagLevi jW d'.nondeg_QV L.bW L.wtW L.hsW.orth hW0 _,
        GSpin.map_mem_flagLevi jV d'.nondeg L.bV L.wtV L.hsV.orth hV0 _⟩
    · rw [hp]
      exact L.weylDisc_lie_pair_map_swap jW jV hW0 hV0 g

end GGPData

end GSpinGGP
