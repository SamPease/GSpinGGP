/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.ParabolicLie
import GSpinGGP.GGP.WtSpan
import GSpinGGP.Foundations.QuasiSplitClass
import GSpinGGP.Foundations.OrthogonalSum

/-!
# Products of two weight vectors in the Lie algebras of a parabolic subgroup

For a splitting `(b, wt)` of the weight filtration of an isotropic flag `F` of a quadratic space
`V` (`IsFlagSplitting`), and vectors `x`, `y` of weights `α`, `β` with `b(x, y) = 0`, the element
`ι x ι y ∈ gspin(V)` lies in the Lie algebra of the Levi subgroup when `α + β = 0`
(`ι_mul_ι_mem_flagLeviLie`) and in the Lie algebra of the unipotent radical when `α + β ≥ 1`
(`ι_mul_ι_mem_flagUnipLie`).  The weight-zero part of a nilpotent element of the parabolic
subalgebra is nilpotent (`isNilpotent_of_add_mem_flagUnipLie`).
-/

noncomputable section

open Module CliffordAlgebra TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GSpinGGP

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

theorem polar_eq_zero_of_bform_eq_zero {x y : V} (h : bform Q x y = 0) :
    QuadraticMap.polar Q x y = 0 := by
  rw [polar_eq_two_mul_bform, h, mul_zero]

/-- `ι x ι y = −ι y ι x` for `b(x, y) = 0`. -/
theorem ι_mul_ι_eq_neg_of_bform_eq_zero {x y : V} (h : bform Q x y = 0) :
    ι Q x * ι Q y = -(ι Q y * ι Q x) := by
  have := ι_mul_ι_add_swap (Q := Q) x y
  rw [polar_eq_zero_of_bform_eq_zero h, map_zero] at this
  exact eq_neg_of_add_eq_zero_left this

/-- `ι x ι y ∈ so(V)` for `b(x, y) = 0`. -/
theorem ι_mul_ι_mem_soSub [Module.Finite K V] {x y : V} (h : bform Q x y = 0) :
    ι Q x * ι Q y ∈ soSub Q := by
  have h' : ι Q y * ι Q x = -(ι Q x * ι Q y) := by
    rw [ι_mul_ι_eq_neg_of_bform_eq_zero h, neg_neg]
  have e : ι Q x * ι Q y = (⅟2 : K) • (ι Q x * ι Q y - ι Q y * ι Q x) := by
    rw [h', sub_neg_eq_add, ← two_smul K, smul_smul, invOf_mul_self, one_smul]
  rw [e]
  exact (soSub Q).smul_mem _ (commutator_ι_mem_soSub Q x y)

/-- **A product of two vectors of total weight `≥ 1` lies in `𝔲_F`**: for `x ∈ V_{≥a}`,
`y ∈ V_{≥c}`, `a + c ≥ 1` and `b(x, y) = 0`, `ι x ι y ∈ flagUnipLie`. -/
theorem ι_mul_ι_mem_flagUnipLie [Module.Finite K V] {F : IsotropicFlag Q} {a c : ℤ}
    (hac : 1 ≤ a + c) {x y : V} (hx : x ∈ flagWt F a) (hy : y ∈ flagWt F c)
    (hxy : bform Q x y = 0) : ι Q x * ι Q y ∈ flagUnipLie Q F := by
  refine ⟨ι_mul_ι_mem_soSub hxy, fun w v hv => ?_⟩
  rw [adV_ι_mul_ι]
  refine sub_mem ?_ ?_
  · by_cases hcw : 1 ≤ c + w
    · rw [polar_eq_zero_of_bform_eq_zero (F.bform_flagWt hcw hy hv), zero_smul]
      exact zero_mem _
    · exact Submodule.smul_mem _ _ (F.flagWt_anti (by omega) hx)
  · by_cases haw : 1 ≤ a + w
    · rw [polar_eq_zero_of_bform_eq_zero (F.bform_flagWt haw hx hv), zero_smul]
      exact zero_mem _
    · exact Submodule.smul_mem _ _ (F.flagWt_anti (by omega) hy)


/-- `y ∈ GSpin(V)` commutes with `ι v` for `v` fixed by `P(y)`. -/
theorem commute_ι_of_mem_fixedSub (y : GSpin Q) {v : V} (hv : v ∈ fixedSub y) :
    Commute ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) (ι Q v) := by
  have hfix : specP Q y v = v := by
    have := LinearMap.mem_ker.mp hv
    simpa [sub_eq_zero] using this
  have e := ι_specP y v
  rw [hfix] at e
  change _ * _ = _ * _
  calc ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q v
      = ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q v *
        ((((y : (CliffordAlgebra Q)ˣ))⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by simp [mul_assoc]
    _ = ι Q v * ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by rw [← e]

/-- `y ∈ GSpin(V)` commutes with `ι x ι z` for `x`, `z` fixed by `P(y)`. -/
theorem commute_ι_mul_ι_of_mem_fixedSub (y : GSpin Q) {x z : V} (hx : x ∈ fixedSub y)
    (hz : z ∈ fixedSub y) :
    Commute ((y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) (ι Q x * ι Q z) :=
  (commute_ι_of_mem_fixedSub y hx).mul_right (commute_ι_of_mem_fixedSub y hz)

/-- **`ι x ι z` commutes with `C(V')` embedded by `j`** when `x`, `z ⊥ j(V')`. -/
theorem commute_ι_mul_ι_map {V' : Type*} [AddCommGroup V'] [Module K V']
    {Q' : QuadraticForm K V'} (j : Q' →qᵢ Q) {x z : V} (hx : ∀ w, bform Q (j w) x = 0)
    (hz : ∀ w, bform Q (j w) z = 0) (c : CliffordAlgebra Q') :
    Commute (ι Q x * ι Q z) (CliffordAlgebra.map j c) := by
  induction c using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
  | ι w =>
    rw [CliffordAlgebra.map_apply_ι]
    have h1 := ι_mul_ι_eq_neg_of_bform_eq_zero (Q := Q) (hx w)
    have h2 := ι_mul_ι_eq_neg_of_bform_eq_zero (Q := Q) (hz w)
    change _ * _ = _ * _
    rw [mul_assoc, ← neg_neg (ι Q z * ι Q (j w)), ← h2, mul_neg, ← mul_assoc,
      ← neg_neg (ι Q x * ι Q (j w)), ← h1, neg_mul, neg_neg, mul_assoc]
  | mul a c ha hc => rw [map_mul]; exact ha.mul_right hc
  | add a c ha hc => rw [map_add]; exact ha.add_right hc

/-- **The Levi part of a nilpotent element of the parabolic subalgebra is nilpotent**: for
`Y ∈ 𝔭_F`, `N ∈ 𝔲_F` with `Y + N` nilpotent, `Y` is nilpotent.  In the weight filtration of
`C(V)`, `Y` has weight `≥ 0` and `N` weight `≥ 1`, so `Y^n ≡ (Y + N)^n = 0` modulo weight `≥ 1`,
and elements of weight `≥ 1` are nilpotent. -/
theorem isNilpotent_of_add_mem_flagUnipLie [Module.Finite K V] (hQ : IsNondeg Q)
    {F : IsotropicFlag Q} {Y N : CliffordAlgebra Q} (hY : Y ∈ flagStabLie Q F)
    (hN : N ∈ flagUnipLie Q F) (h : IsNilpotent (Y + N)) : IsNilpotent Y := by
  have hY0 : Y ∈ wtFil Q (flagWt F) 0 :=
    mem_wtFil_zero_of_mem_gspin hQ F.isWtFil (F.orthogonal_flagWt_le hQ) hY.1 hY.2
  have hN1 := mem_wtFil_one_of_mem_flagUnipLie hQ hN
  have hpow : ∀ n : ℕ, Y ^ n ∈ wtFil Q (flagWt F) 0 ∧
      (Y + N) ^ n - Y ^ n ∈ wtFil Q (flagWt F) 1 := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, by simp⟩
      rw [pow_zero, ← map_one (algebraMap K (CliffordAlgebra Q))]
      exact algebraMap_mem_wtFil 1 le_rfl
    | succ n ih =>
      refine ⟨by simpa [pow_succ] using mul_mem_wtFil ih.1 hY0, ?_⟩
      have e : (Y + N) ^ (n + 1) - Y ^ (n + 1) =
          ((Y + N) ^ n - Y ^ n) * (Y + N) + Y ^ n * N := by
        rw [pow_succ, pow_succ]; noncomm_ring
      rw [e]
      refine add_mem ?_ ?_
      · have hYN : Y + N ∈ wtFil Q (flagWt F) 0 := add_mem hY0 (wtFil_anti (by norm_num) hN1)
        simpa using mul_mem_wtFil ih.2 hYN
      · simpa using mul_mem_wtFil ih.1 hN1
  obtain ⟨n, hn⟩ := h
  have h1 := (hpow n).2
  rw [hn, zero_sub, neg_mem_iff] at h1
  obtain ⟨m, hm⟩ := isNilpotent_of_mem_wtFil_one F.isWtFil h1
  exact ⟨n * m, by rw [pow_mul, hm]⟩

section Weights

variable {κ : Type*} [Finite κ] {b : Basis κ K V} {wt : κ → ℤ}

/-- `b(y, P_w v) = b(y, v)` if `y` has weight `−w`, and `0` otherwise. -/
theorem bform_wtProj (horth : ∀ i j, wt i + wt j ≠ 0 → bform Q (b i) (b j) = 0) {β : ℤ}
    {y : V} (hy : y ∈ wtSpan b wt β) (w : ℤ) (v : V) :
    bform Q y (wtProj b wt w v) = if β + w = 0 then bform Q y v else 0 := by
  have := Fintype.ofFinite κ
  split_ifs with h
  · have hd : bform Q y (v - wtProj b wt w v) = 0 := by
      rw [← b.sum_repr (v - wtProj b wt w v), map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, map_sub, Finsupp.sub_apply, repr_wtProj]
      by_cases hi : wt i = w
      · rw [ite_eq_left hi, sub_self, zero_smul]
      · rw [bform_eq_zero_of_mem_wtSpan horth hy (basis_mem_wtSpan i) (by omega), smul_zero]
    rw [map_sub, sub_eq_zero] at hd
    exact hd.symm
  · have hP : wtProj b wt w v ∈ wtSpan b wt w := by
      rw [← isHomog_iff_mem_wtSpan, isHomog_iff_wtProj, ← LinearMap.comp_apply,
        wtProj_comp_self]
    exact bform_eq_zero_of_mem_wtSpan horth hy hP h

/-- **A product of two vectors of opposite weights lies in `Lie(M)`**: for `x`, `y` of weights
`α`, `β` with `α + β = 0`, `ι x ι y ∈ flagLeviLie`. -/
theorem ι_mul_ι_mem_flagLeviLie (horth : ∀ i j, wt i + wt j ≠ 0 → bform Q (b i) (b j) = 0)
    {α β : ℤ} (hαβ : α + β = 0) {x y : V} (hx : x ∈ wtSpan b wt α)
    (hy : y ∈ wtSpan b wt β) : ι Q x * ι Q y ∈ flagLeviLie Q b wt := by
  refine ⟨ι_mul_ι_mem_gspin Q x y, fun w => LinearMap.ext fun v => ?_⟩
  simp only [LinearMap.comp_apply, adV_ι_mul_ι, map_sub, map_smul,
    wtProj_apply_of_mem_wtSpan hx, wtProj_apply_of_mem_wtSpan hy, polar_eq_two_mul_bform,
    bform_wtProj horth hx, bform_wtProj horth hy]
  split_ifs <;> first | rfl | (exfalso; omega) | simp

end Weights


section DualWeights

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {b : Basis κ K V} {wt : κ → ℤ}

/-- **The `b`-dual vector of `bᵢ` has weight `−wtᵢ`** (for a basis with `b(bᵢ, bⱼ) = 0` unless
`wtᵢ + wtⱼ = 0`). -/
theorem dualBasis_mem_wtSpan (hQ : IsNondeg Q)
    (horth : ∀ i j, wt i + wt j ≠ 0 → bform Q (b i) (b j) = 0) (i : κ) :
    (bform Q).dualBasis hQ b i ∈ wtSpan b wt (-wt i) := by
  rw [← isHomog_iff_mem_wtSpan]
  intro k hk
  set dv := (bform Q).dualBasis hQ b i
  have hD : ∀ j, bform Q dv (b j) = if j = i then 1 else 0 := fun j =>
    LinearMap.BilinForm.apply_dualBasis_left hQ b i j
  have hP : wtProj b wt (wt k) dv = 0 := by
    refine (isNondeg_iff Q).1 hQ _ fun v => ?_
    rw [← b.sum_repr v, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, bform_comm, bform_wtProj horth (basis_mem_wtSpan j)]
    split_ifs with hjk
    · rw [bform_comm, hD, ite_eq_right, smul_zero]
      rintro rfl; omega
    · rw [smul_zero]
  have := congrArg (fun x => b.repr x k) hP
  simp only [repr_wtProj, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
  exact this

/-- At most as many basis vectors of negative weight as of positive weight. -/
theorem card_neg_le_card_pos (hQ : IsNondeg Q)
    (horth : ∀ i j, wt i + wt j ≠ 0 → bform Q (b i) (b j) = 0) :
    Fintype.card {i // wt i < 0} ≤ Fintype.card {i // 0 < wt i} := by
  have := Module.Finite.of_basis b
  set P := Submodule.span K (Set.range fun k : {k // 0 < wt k} => b k)
  have hP : finrank K P ≤ Fintype.card {k // 0 < wt k} := finrank_range_le_card _
  have hmem : ∀ i : {i // wt i < 0}, (bform Q).dualBasis hQ b i ∈ P := fun i => by
    have h0 := dualBasis_mem_wtSpan hQ horth i.1
    unfold wtSpan at h0
    refine Submodule.span_mono ?_ h0
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨⟨k, by simp only [Set.mem_ofPred_eq] at hk; have := i.2; omega⟩, rfl⟩
  let g : {i // wt i < 0} → P := fun i => ⟨_, hmem i⟩
  have hg : LinearIndependent K g := by
    refine LinearIndependent.of_comp P.subtype ?_
    exact ((bform Q).dualBasis hQ b).linearIndependent.comp Subtype.val Subtype.val_injective
  exact hg.fintype_card_le_finrank.trans hP

/-- As many basis vectors of negative weight as of positive weight. -/
theorem card_neg_eq_card_pos (hQ : IsNondeg Q)
    (horth : ∀ i j, wt i + wt j ≠ 0 → bform Q (b i) (b j) = 0) :
    Fintype.card {i // wt i < 0} = Fintype.card {i // 0 < wt i} := by
  refine le_antisymm (card_neg_le_card_pos hQ horth) ?_
  have h := card_neg_le_card_pos (wt := -wt) hQ (fun i j hij => horth i j (by
    simp only [Pi.neg_apply] at hij; omega))
  simp only [Pi.neg_apply, Left.neg_neg_iff, Left.neg_pos_iff] at h
  exact h

/-- **A hyperbolic basis of the nonzero weights, ordered by weight**: vectors `h₀, …, h_{2n−1}`
with `b(h_a, h_c) = δ_{a+c+1, 2n}`, `h_a` of weight `γ_a`, `γ_{2n−1−a} = −γ_a`, and
`1 ≤ γ_0 ≤ ⋯ ≤ γ_{n−1}`; `n` is the number of basis vectors of positive weight (and of negative
weight).  The `h_a`, `a < n`, are the basis vectors of positive weight, sorted; the others are
their `b`-duals. -/
theorem exists_hypWtData (hQ : IsNondeg Q)
    (horth : ∀ i j, wt i + wt j ≠ 0 → bform Q (b i) (b j) = 0) :
    ∃ (n : ℕ) (h : ℕ → V) (γ : ℕ → ℤ),
      Fintype.card {i // 0 < wt i} = n ∧ Fintype.card {i // wt i < 0} = n ∧
      (∀ a c, a < 2 * n → c < 2 * n →
        bform Q (h a) (h c) = if a + c + 1 = 2 * n then 1 else 0) ∧
      (∀ a, a < 2 * n → h a ∈ wtSpan b wt (γ a)) ∧ (∀ a, 2 * n ≤ a → h a = 0) ∧
      (∀ a, a < n → 1 ≤ γ a) ∧ (∀ a, a < n → γ (2 * n - 1 - a) = -γ a) ∧
      (∀ a c, a ≤ c → c < n → γ a ≤ γ c) := by
  set n := Fintype.card {i // 0 < wt i}
  let eP : Fin n ≃ {i // 0 < wt i} := (Fintype.equivFin _).symm
  let key : Fin n → ℤ := fun a => wt (eP a).1
  let σ := Tuple.sort key
  have hmono : Monotone (key ∘ σ) := Tuple.monotone_sort key
  let idx : Fin n → κ := fun a => (eP (σ a)).1
  have hinj : Function.Injective idx := fun a c hac =>
    σ.injective (eP.injective (Subtype.val_injective hac))
  have hpos : ∀ a, 0 < wt (idx a) := fun a => (eP (σ a)).2
  set D := (bform Q).dualBasis hQ b
  have hD : ∀ i j, bform Q (D i) (b j) = if j = i then 1 else 0 := fun i j =>
    LinearMap.BilinForm.apply_dualBasis_left hQ b i j
  let h : ℕ → V := fun m => if hm : m < n then b (idx ⟨m, hm⟩)
    else if hm' : m < 2 * n then D (idx ⟨2 * n - 1 - m, by omega⟩) else 0
  let γ : ℕ → ℤ := fun m => if hm : m < n then wt (idx ⟨m, hm⟩)
    else if hm' : m < 2 * n then -wt (idx ⟨2 * n - 1 - m, by omega⟩) else 0
  have hγmem : ∀ a, a < 2 * n → h a ∈ wtSpan b wt (γ a) := by
    intro a ha
    by_cases h1 : a < n
    · simp only [h, γ, dite_eq_left h1]; exact basis_mem_wtSpan _
    · simp only [h, γ, dite_eq_right h1, dite_eq_left ha]; exact dualBasis_mem_wtSpan hQ horth _
  refine ⟨n, h, γ, rfl, card_neg_eq_card_pos hQ horth, fun a c ha hc => ?_, hγmem,
    fun a ha => by
      simp only [h, dite_eq_right (show ¬ a < n by omega), dite_eq_right (show ¬ a < 2 * n by omega)],
    fun a ha => by simp only [γ, dite_eq_left ha]; exact hpos _,
    fun a ha => ?_, fun a c hac hc => ?_⟩
  · by_cases h1 : a < n <;> by_cases h2 : c < n
    · rw [ite_eq_right (by omega)]
      simp only [h, dite_eq_left h1, dite_eq_left h2]
      exact horth _ _ (by have := hpos ⟨a, h1⟩; have := hpos ⟨c, h2⟩; omega)
    · simp only [h, dite_eq_left h1, dite_eq_right h2, dite_eq_left hc]
      rw [bform_comm, hD]
      by_cases hac : a + c + 1 = 2 * n
      · rw [ite_eq_left (congrArg idx (Fin.ext (by simp; omega))), ite_eq_left hac]
      · rw [ite_eq_right (fun he => hac (by have := congrArg Fin.val (hinj he); simp at this; omega)),
          ite_eq_right hac]
    · simp only [h, dite_eq_right h1, dite_eq_left ha, dite_eq_left h2]
      rw [hD]
      by_cases hac : a + c + 1 = 2 * n
      · rw [ite_eq_left (congrArg idx (Fin.ext (by simp; omega))), ite_eq_left hac]
      · rw [ite_eq_right (fun he => hac (by have := congrArg Fin.val (hinj he); simp at this; omega)),
          ite_eq_right hac]
    · rw [ite_eq_right (by omega)]
      refine bform_eq_zero_of_mem_wtSpan horth (hγmem a ha) (hγmem c hc) ?_
      simp only [γ, dite_eq_right h1, dite_eq_left ha, dite_eq_right h2, dite_eq_left hc]
      have := hpos ⟨2 * n - 1 - a, by omega⟩; have := hpos ⟨2 * n - 1 - c, by omega⟩; omega
  · simp only [γ, dite_eq_left ha, dite_eq_right (show ¬ 2 * n - 1 - a < n by omega),
      dite_eq_left (show 2 * n - 1 - a < 2 * n by omega)]
    congr 3
    ext; simp; omega
  · simp only [γ, dite_eq_left hc, dite_eq_left (lt_of_le_of_lt hac hc)]
    exact hmono (show (⟨a, by omega⟩ : Fin n) ≤ ⟨c, hc⟩ from hac)

end DualWeights

section HypComplement

variable {κ : Type*} [Fintype κ] {b : Basis κ K V} {wt : κ → ℤ}
variable {V' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  {Q' : QuadraticForm K V'}

omit [Invertible (2 : K)] [FiniteDimensional K V'] in
theorem card_eq_card_zero_add_card_neg_add_card_pos :
    Fintype.card κ = Fintype.card {i // wt i = 0} + Fintype.card {i // wt i < 0} +
      Fintype.card {i // 0 < wt i} := by
  classical
  simp only [Fintype.card_subtype, Finset.card_filter, ← Finset.sum_add_distrib]
  rw [← Finset.card_univ, Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> omega

omit [Invertible (2 : K)] [FiniteDimensional K V'] in
theorem finrank_wtSpan (w : ℤ) : finrank K (wtSpan b wt w) = Fintype.card {i // wt i = w} := by
  have e : wtSpan b wt w = Submodule.span K (Set.range fun i : {i // wt i = w} => b i) := by
    change Submodule.span K (b '' {j | wt j = w}) = _
    rw [Set.image_eq_range]; rfl
  rw [e]
  exact finrank_span_eq_card (b.linearIndependent.comp (Subtype.val : {i // wt i = w} → κ)
    Subtype.val_injective)

/-- **The complement of the weight-zero space has dimension `2n`**, `n` the number of basis
vectors of positive weight. -/
theorem finrank_orthogonal_range_of_wtSpan_zero (hQ : IsNondeg Q)
    (horth : ∀ i j, wt i + wt j ≠ 0 → bform Q (b i) (b j) = 0) (j : Q' →qᵢ Q) (hj : IsNondeg Q')
    (h0 : wtSpan b wt 0 = LinearMap.range j.toLinearMap) :
    finrank K ((bform Q).orthogonal (LinearMap.range j.toLinearMap)) =
      2 * Fintype.card {i // 0 < wt i} := by
  classical
  have := Module.Finite.of_basis b
  have hc := Submodule.finrank_add_eq_of_isCompl (isCompl_range_orthogonal j hj)
  rw [← h0, finrank_wtSpan, Module.finrank_eq_card_basis b,
    card_eq_card_zero_add_card_neg_add_card_pos (wt := wt), card_neg_eq_card_pos hQ horth] at hc
  rw [← h0]
  omega

/-- **`V ≅ Hⁿ ⊥ V'`** for a splitting whose weight-zero space is the image of `j : V' → V`, in
the monoid of classes of nondegenerate forms: `n` is the number of basis vectors of positive
weight.  The positive-weight vectors span a totally isotropic subspace of dimension `n` of the
`2n`-dimensional complement `j(V')^⊥`, which is therefore hyperbolic (Witt decomposition). -/
theorem formClass_eq_of_wtSpan_zero (hQ : IsNondeg Q)
    (horth : ∀ i j, wt i + wt j ≠ 0 → bform Q (b i) (b j) = 0) (j : Q' →qᵢ Q) (hj : IsNondeg Q')
    (h0 : wtSpan b wt 0 = LinearMap.range j.toLinearMap) [FiniteDimensional K V] :
    formClass Q ((isNondeg_iff_nondegenerate Q).1 hQ) =
      Fintype.card {i // 0 < wt i} • hyperbolicClass K +
        formClass Q' ((isNondeg_iff_nondegenerate Q').1 hj) := by
  classical
  set S := (bform Q).orthogonal (LinearMap.range j.toLinearMap)
  set n := Fintype.card {i // 0 < wt i}
  obtain ⟨E⟩ := equivalent_prod_orthogonal_range j hj
  have hnS : IsNondeg (Q.comp S.subtype) :=
    LeviAux.isNondeg_prod_right (LeviAux.isNondeg_of_isometryEquiv E hQ)
  obtain ⟨ka, Qa, -, ⟨I⟩, hdim⟩ := witt_decomposition (Q.comp S.subtype) hnS
  -- the span of the positive-weight vectors is totally isotropic and lies in `S`
  set P := Submodule.span K (Set.range fun k : {k // 0 < wt k} => b k)
  have hP1 : ∀ x ∈ P, ∀ k : {k // 0 < wt k}, bform Q x (b k) = 0 := by
    intro x hx k
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      exact horth _ _ (by have := k.2; have := l.2; omega)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
  have hP2 : ∀ x ∈ P, ∀ y ∈ P, bform Q x y = 0 := by
    intro x hx y hy
    induction hy using Submodule.span_induction with
    | mem z hz => obtain ⟨l, rfl⟩ := hz; exact hP1 x hx l
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul c y _ hy => rw [map_smul, hy, smul_zero]
  have hPS : P ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rintro _ ⟨v, rfl⟩
    have hv : j v ∈ wtSpan b wt 0 := by rw [h0]; exact ⟨v, rfl⟩
    exact bform_eq_zero_of_mem_wtSpan horth hv (basis_mem_wtSpan k.1) (by have := k.2; omega)
  have hPn : finrank K P = n :=
    finrank_span_eq_card (b.linearIndependent.comp Subtype.val Subtype.val_injective)
  set U := P.comap S.subtype
  have hU : finrank K U = n := by
    rw [(Submodule.comapSubtypeEquivOfLe hPS).finrank_eq, hPn]
  have hiso : IsTotallyIsotropic (Q.comp S.subtype) U := by
    intro u hu
    change Q (u : V) = 0
    rw [← QuadraticMap.associated_eq_self_apply K Q]
    exact hP2 _ hu _ hu
  have hw := LeviAux.finrank_le_wittIndex _ U hiso
  have hSd : finrank K S = 2 * n := finrank_orthogonal_range_of_wtSpan_zero hQ horth j hj h0
  have hka : ka = 0 := by omega
  have hwn : wittIndex (Q.comp S.subtype) = n := by omega
  subst hka
  have nQa : IsNondeg Qa := LeviAux.isNondeg_prod_right (LeviAux.isNondeg_of_isometryEquiv I hnS)
  have nS := (isNondeg_iff_nondegenerate _).1 hnS
  have cS : formClass (Q.comp S.subtype) nS = n • hyperbolicClass K := by
    rw [← hwn, ← formClass_hypForm, ← add_zero (formClass (hypForm K _) _),
      ← (formClass_eq_zero_iff Qa ((isNondeg_iff_nondegenerate _).1 nQa)).2 (by simp),
      ← formClass_prod, formClass_eq_iff]
    exact ⟨I⟩
  rw [add_comm, ← cS, ← formClass_prod, formClass_eq_iff]
  exact ⟨E⟩

end HypComplement

end GSpinGGP
