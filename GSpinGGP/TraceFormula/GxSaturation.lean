/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GxScuspProdFn

/-!
# Saturation of good domains at `diag x` along the unipotent radicals of `G_x`

Let `x ∈ GSpin(W)(F)` be semisimple and `Ω_x ⊆ G_x(F)` open, closed and `G_x(F)`-invariant
(e.g. a good domain, `IsGoodDomain`).  For a parabolic subgroup `P = P_{F_W} × P_{F_V}` of `G`
containing `diag x`, `p ∈ (P ∩ G_x)(F)` and `u ∈ (U ∩ G_x)(F)`, `p u ∈ Ω_x ↔ p ∈ Ω_x`
(`mul_mem_iff_of_isClopen_conj`).  Hence the saturation hypothesis of
`isGxStronglyCuspidal_indicator_prodFn` holds for every good domain
(`isGxStronglyCuspidal_indicator_prodFn_of_isGoodDomain`).

The argument is the contraction argument of Beuzart-Plessis, Astérisque 418, p. 108 (multiplication
by an invariant function preserves strong cuspidality), for the group `G_x`: an element `c` of
`G_x(F)` contracting `(U ∩ G_x)(F)` gives `c^k (p u) c^{-k} → L` with `L` independent of `u`; a
closed invariant set containing `p u` (or `p`) contains `L`, and an open invariant set containing
`L` contains `p` (or `p u`) (`IsClopen.mem_iff_of_tendsto`).

* `pow_finrank_eq_one_of_mul_eq_scalarGSpin_mul`: a scalar `s` with `T m = s m T` in `GSpin(V)`
  satisfies `s ^ dim C(V) = 1` (apply the norm of `C(V)`); so `T ^ dim C(V)` commutes with `m`.
* `IsFlagSplitting.exists_tendsto_conj_pow`: with `N = dim C(V)`, conjugation by `(T^N)^k` (`T` a
  lift of a cocharacter splitting the flag) contracts `p u` to a limit independent of `u ∈ N_F`,
  with no central correction.
* `exists_tendsto_conj_whittB`: the same in `G = GSpin(W) × GSpin(V)` for `P_{F_W} × P_{F_V}`.
* The contractor of `G_x = centProd(G'_x × T_x × T_x)` is `centProd(c', c₁, c₂)`, with `c'` from
  `exists_tendsto_conj_whittB` for `G'_x` and `c₁`, `c₂` contracting the parabolic subgroups
  `T_x ∩ P_{F_W}`, `T_x ∩ P_{F''_V}` of `T_x` (`IsTxContractible`).
-/

noncomputable section

open CliffordAlgebra Module Filter Topology

namespace GSpinGGP

/-! ## 1. Clopen sets and contractions -/

/-- **Two points with sequences of the same limit**: if `f i ∈ S ↔ a ∈ S` and `g i ∈ S ↔ b ∈ S` for
all `i`, `f`, `g` tend to the same limit and `S` is open and closed, then `a ∈ S ↔ b ∈ S`. -/
theorem IsClopen.mem_iff_of_tendsto {X ι : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsClopen S) {l : Filter ι} [l.NeBot] {f g : ι → X} {a b L : X}
    (hf : Tendsto f l (𝓝 L)) (hg : Tendsto g l (𝓝 L)) (hfa : ∀ i, f i ∈ S ↔ a ∈ S)
    (hgb : ∀ i, g i ∈ S ↔ b ∈ S) : a ∈ S ↔ b ∈ S := by
  constructor
  · intro ha
    have hL : L ∈ S := hS.1.mem_of_tendsto hf (Eventually.of_forall fun i => (hfa i).2 ha)
    obtain ⟨i, hi⟩ := (hg.eventually (hS.2.mem_nhds hL)).exists
    exact (hgb i).1 hi
  · intro hb
    have hL : L ∈ S := hS.1.mem_of_tendsto hg (Eventually.of_forall fun i => (hgb i).2 hb)
    obtain ⟨i, hi⟩ := (hf.eventually (hS.2.mem_nhds hL)).exists
    exact (hfa i).1 hi

/-! ## 2. Removing the central drift -/

section Scalar

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {Q : QuadraticForm K V}

omit [FiniteDimensional K V] in
/-- `T m = s m T` gives `T^k m = s^k m T^k`. -/
theorem pow_mul_eq_scalarGSpin_mul {T m : GSpin Q} {s : Kˣ}
    (h : T * m = scalarGSpin Q s * (m * T)) (k : ℕ) :
    T ^ k * m = scalarGSpin Q (s ^ k) * (m * T ^ k) := by
  have hcen : ∀ (c : Kˣ) (g : GSpin Q), scalarGSpin Q c * g = g * scalarGSpin Q c :=
    fun c g => (Subgroup.mem_center_iff.1 (scalarGSpin_mem_center Q c) g).symm
  induction k with
  | zero => simp
  | succ k ih =>
    calc T ^ (k + 1) * m = T * (T ^ k * m) := by rw [pow_succ', mul_assoc]
      _ = scalarGSpin Q (s ^ k) * ((T * m) * T ^ k) := by
        rw [ih, ← mul_assoc, ← hcen, mul_assoc, mul_assoc]
      _ = scalarGSpin Q (s ^ (k + 1)) * (m * T ^ (k + 1)) := by
        rw [h, pow_succ s k, map_mul, pow_succ' T k]
        simp only [mul_assoc]

/-- **The drift scalar is a root of unity**: `T m = s m T` in `GSpin(V)` forces
`s ^ dim C(V) = 1`, by applying the norm `N_{C(V)/K}` (multiplicative, `s ↦ s ^ dim C(V)` on
scalars). -/
theorem pow_finrank_eq_one_of_mul_eq_scalarGSpin_mul {T m : GSpin Q} {s : Kˣ}
    (h : T * m = scalarGSpin Q s * (m * T)) : s ^ finrank K (CliffordAlgebra Q) = 1 := by
  set ν : GSpin Q →* Kˣ :=
    (Units.map (Algebra.norm K : CliffordAlgebra Q →* K)).comp (GSpin Q).subtype with hν
  have h1 := congrArg ν h
  simp only [map_mul] at h1
  rw [mul_comm (ν m) (ν T)] at h1
  have h2 : ν (scalarGSpin Q s) = 1 := mul_eq_right.1 h1.symm
  refine Units.ext ?_
  have h3 := congrArg (fun u : Kˣ => (u : K)) h2
  simp only [hν, MonoidHom.coe_comp, Function.comp_apply, Units.coe_map,
    Subgroup.coe_subtype, Units.val_one] at h3
  rw [Units.val_pow_eq_pow_val, Units.val_one, ← Algebra.norm_algebraMap (S := CliffordAlgebra Q)]
  exact h3

/-- **`T ^ dim C(V)` commutes with `m`** when `T m = s m T` for a scalar `s`. -/
theorem pow_finrank_mul_eq_of_mul_eq_scalarGSpin_mul {T m : GSpin Q} {s : Kˣ}
    (h : T * m = scalarGSpin Q s * (m * T)) :
    T ^ finrank K (CliffordAlgebra Q) * m = m * T ^ finrank K (CliffordAlgebra Q) := by
  rw [pow_mul_eq_scalarGSpin_mul h, pow_finrank_eq_one_of_mul_eq_scalarGSpin_mul h, map_one,
    one_mul]

end Scalar

/-! ## 3. Contraction of `P_F` without central correction -/

section Limit

variable {K : Type*} [NontriviallyNormedField K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
variable {F : IsotropicFlag Q} {n : Type*} [Fintype n] {b : Basis n K V} {wt : n → ℤ}

/-- **Contraction of `P_F` by a given cocharacter lift**: for a splitting `(b, wt)` of the flag and
`T` acting by `bᵢ ↦ τ^{wtᵢ} bᵢ` (`0 < |τ| < 1`), every `p ∈ P_F` has a scalar `s` with
`s ^ dim C(V) = 1` and a limit `L` with `s^{-k} T^k (p u) T^{-k} → L` for all `u ∈ N_F`. -/
theorem IsFlagSplitting.exists_tendsto_conj (hQ : IsNondeg Q) (hs : IsFlagSplitting F b wt)
    {τ : K} (hτ : τ ≠ 0) (hτ1 : ‖τ‖ < 1) {T : GSpin Q}
    (hT : ∀ i, specP Q T (b i) = τ ^ wt i • b i) {p : GSpin Q} (hp : p ∈ flagStab F) :
    ∃ (s : Kˣ) (L : GSpin Q), s ^ finrank K (CliffordAlgebra Q) = 1 ∧ ∀ u ∈ flagUnip F,
      Tendsto (fun k : ℕ => scalarGSpin Q (s ^ k)⁻¹ * (T ^ k * (p * u) * (T ^ k)⁻¹)) atTop
        (𝓝 L) := by
  classical
  obtain ⟨m, y, rfl, hm, hy, hy'⟩ := hs.exists_levi_decomp hQ hp
  obtain ⟨s, hsm⟩ := exists_mul_eq_scalarGSpin_mul_of_isHomog hQ hT hm
  have hTk := pow_mul_eq_scalarGSpin_mul hsm
  -- the conjugates, rewritten through the Levi decomposition
  have hq : ∀ (u : GSpin Q) (k : ℕ),
      scalarGSpin Q (s ^ k)⁻¹ * (T ^ k * (m * y * u) * (T ^ k)⁻¹) =
        m * (T ^ k * (y * u) * (T ^ k)⁻¹) := by
    intro u k
    rw [show T ^ k * (m * y * u) = T ^ k * m * (y * u) by group, hTk, map_inv]
    group
  obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem_wtFil_of_raisesFil hQ hy
  obtain ⟨c', hc'⟩ := exists_sub_algebraMap_mem_wtFil_of_raisesFil hQ hy'
  set C := CliffordAlgebra Q
  have : T2Space C := TauCeti.ModuleTopology.t2Space (Module.finBasis K C)
  -- weight `≥ 0` membership of the factors
  have h0 : ∀ {x : C} {a : K}, x - algebraMap K C a ∈ wtFil Q (flagWt F) 1 →
      x ∈ wtFil Q (flagWt F) 0 := fun {x a} h => by
    rw [← sub_add_cancel x (algebraMap K C a)]
    exact add_mem (wtFil_anti (by norm_num) h) (algebraMap_mem_wtFil a le_rfl)
  have hlim : ∀ u ∈ flagUnip F, ∃ L : Cˣ, (L : C) = (m : Cˣ) * algebraMap K C c ∧
      Tendsto (fun k : ℕ => ((scalarGSpin Q (s ^ k)⁻¹ * (T ^ k * (m * y * u) * (T ^ k)⁻¹) :
        GSpin Q) : Cˣ)) atTop (𝓝 L) := by
    intro u hu
    have hu1 := sub_one_mem_wtFil_of_mem_flagUnip hQ hu
    have hu1' := sub_one_mem_wtFil_of_mem_flagUnip hQ ((flagUnip F).inv_mem hu)
    -- `y u = c + (positive weight)`, `u⁻¹ y⁻¹ = c' + (positive weight)`
    have hyu : ((y : Cˣ) : C) * ((u : Cˣ) : C) - algebraMap K C c ∈ wtFil Q (flagWt F) 1 := by
      have : ((y : Cˣ) : C) * ((u : Cˣ) : C) - algebraMap K C c =
          (((y : Cˣ) : C) - algebraMap K C c) * ((u : Cˣ) : C) +
            algebraMap K C c * (((u : Cˣ) : C) - 1) := by noncomm_ring
      rw [this]
      exact add_mem
        (wtFil_anti (by norm_num) (mul_mem_wtFil hc (h0 (a := 1) (by simpa using hu1))))
        (wtFil_anti (by norm_num) (mul_mem_wtFil (algebraMap_mem_wtFil c le_rfl) hu1))
    have huy : (((u⁻¹ : GSpin Q) : Cˣ) : C) * (((y⁻¹ : GSpin Q) : Cˣ) : C) - algebraMap K C c' ∈
        wtFil Q (flagWt F) 1 := by
      have : (((u⁻¹ : GSpin Q) : Cˣ) : C) * (((y⁻¹ : GSpin Q) : Cˣ) : C) - algebraMap K C c' =
          ((((u⁻¹ : GSpin Q) : Cˣ) : C) - 1) * (((y⁻¹ : GSpin Q) : Cˣ) : C) +
            ((((y⁻¹ : GSpin Q) : Cˣ) : C) - algebraMap K C c') := by noncomm_ring
      rw [this]
      exact add_mem (wtFil_anti (by norm_num) (mul_mem_wtFil hu1' (h0 hc'))) hc'
    have hA := tendsto_gConj_pow_of_sub_mem_wtFil hs hτ hτ1 hT hyu
    have hB := tendsto_gConj_pow_of_sub_mem_wtFil hs hτ hτ1 hT huy
    refine Units.exists_tendsto_of_tendsto_val_of_tendsto_inv
      (b := algebraMap K C c' * (((m⁻¹ : GSpin Q) : Cˣ) : C)) ?_ ?_
    · simp_rw [hq]
      exact (hA.const_mul _).congr fun k => by
        simp [gConj, mul_assoc]
    · simp_rw [hq]
      exact (hB.mul_const _).congr fun k => by
        simp [gConj, mul_assoc]
  obtain ⟨L₁, hL₁, hT₁⟩ := hlim 1 (flagUnip F).one_mem
  have hL₁mem : L₁ ∈ GSpin Q :=
    (isClosed_GSpin Q).mem_of_tendsto hT₁ (Eventually.of_forall fun k => SetLike.coe_mem _)
  refine ⟨s, ⟨L₁, hL₁mem⟩, pow_finrank_eq_one_of_mul_eq_scalarGSpin_mul hsm, fun u hu => ?_⟩
  obtain ⟨L, hL, hTL⟩ := hlim u hu
  have : L = L₁ := Units.ext (hL.trans hL₁.symm)
  subst this
  exact tendsto_subtype_rng.2 hTL

/-- **Contraction of `P_F` without central correction**: with `N = dim C(V)`, conjugation by
`(T^N)^k` sends `p u` (`p ∈ P_F`, `u ∈ N_F`) to a limit independent of `u` (the scalars of
`IsFlagSplitting.exists_tendsto_conj` are `N`-th roots of unity). -/
theorem IsFlagSplitting.exists_tendsto_conj_pow (hQ : IsNondeg Q) (hs : IsFlagSplitting F b wt)
    {τ : K} (hτ : τ ≠ 0) (hτ1 : ‖τ‖ < 1) {T : GSpin Q}
    (hT : ∀ i, specP Q T (b i) = τ ^ wt i • b i) {p : GSpin Q} (hp : p ∈ flagStab F) :
    ∃ L : GSpin Q, ∀ u ∈ flagUnip F,
      Tendsto (fun k : ℕ => (T ^ finrank K (CliffordAlgebra Q)) ^ k * (p * u) *
        ((T ^ finrank K (CliffordAlgebra Q)) ^ k)⁻¹) atTop (𝓝 L) := by
  obtain ⟨s, L, hsN, hL⟩ := hs.exists_tendsto_conj hQ hτ hτ1 hT hp
  set N := finrank K (CliffordAlgebra Q)
  have hN : 0 < N := Module.finrank_pos
  refine ⟨L, fun u hu => ((hL u hu).comp (tendsto_id.const_mul_atTop' hN)).congr fun k => ?_⟩
  simp only [Function.comp_apply, id, ← pow_mul, pow_mul s, hsN, one_pow, inv_one, map_one,
    one_mul]

/-- **A contractor of `P_F` without central correction**: some `T ∈ GSpin(V)` has, for every
`p ∈ P_F`, `T^k (p u) T^{-k} → L` for all `u ∈ N_F`, with `L` independent of `u`. -/
theorem exists_tendsto_conj_pow_flagStab (hQ : IsNondeg Q) (F : IsotropicFlag Q) :
    ∃ T : GSpin Q, ∀ p ∈ flagStab F, ∃ L : GSpin Q, ∀ u ∈ flagUnip F,
      Tendsto (fun k : ℕ => T ^ k * (p * u) * (T ^ k)⁻¹) atTop (𝓝 L) := by
  obtain ⟨n, _, _, b, wt, hs⟩ := exists_flagSplitting hQ F
  obtain ⟨τ, hτ0, hτ1⟩ := NormedField.exists_norm_lt_one K
  obtain ⟨T, hT⟩ := hs.exists_cochar_lift hQ (norm_pos_iff.1 hτ0)
  exact ⟨_, fun p hp => hs.exists_tendsto_conj_pow hQ (norm_pos_iff.1 hτ0) hτ1 hT hp⟩

end Limit

namespace GGPData

/-! ## 4. Contraction of `P_{F_W} × P_{F_V}` in `G` -/

section Whitt

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

/-- **A contractor of `P = P_{F_W} × P_{F_V}`**: some `c ∈ G(F)` has, for every `p ∈ P(F)`,
`c^k (p u) c^{-k} → L` for all `u ∈ U(F)`, with `L` independent of `u`
(`exists_tendsto_conj_pow_flagStab` in each factor). -/
theorem exists_tendsto_conj_whittB (d : GGPData F) (FW : IsotropicFlag d.QW)
    (FV : IsotropicFlag d.QV) :
    ∃ c : ↥d.G, ∀ p ∈ d.whittB FW FV, ∃ L : ↥d.G, ∀ u ∈ d.whittU FW FV,
      Tendsto (fun k : ℕ => c ^ k * (p * u) * (c ^ k)⁻¹) atTop (𝓝 L) := by
  obtain ⟨TW, hTW⟩ := exists_tendsto_conj_pow_flagStab d.nondeg FW
  obtain ⟨TV, hTV⟩ := exists_tendsto_conj_pow_flagStab d.nondeg_QV FV
  refine ⟨d.pair (TW, TV), fun p hp => ?_⟩
  obtain ⟨LW, hW⟩ := hTW _ hp.1
  obtain ⟨LV, hV⟩ := hTV _ hp.2
  refine ⟨d.pair (LW, LV), fun u hu => ?_⟩
  refine ((d.continuous_pair.tendsto _).comp ((hW _ hu.1).prodMk_nhds (hV _ hu.2))).congr
    fun k => d.G_ext ?_ ?_ <;>
  simp [d.fst_pair, d.snd_pair]

end Whitt

/-! ## 5. Saturation in `G_x` -/

section Saturation

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)}

/-- **Open, closed, `G_x(F)`-invariant subsets of `G_x(F)` are saturated along `U ∩ G_x`**: for
`P = P_{F_W} × P_{F_V} ∋ diag x`, `p ∈ (P ∩ G_x)(F)` and `u ∈ (U ∩ G_x)(F)`,
`p u ∈ Ω_x ↔ p ∈ Ω_x`.  Write `p = centProd(g', t₁, t₂)`, `u = centProd(u', v₁, v₂)`
(`centProd_mem_whittB_iff`, `exists_centProd_eq_of_mem_whittU`) and contract with
`c = centProd(c', c₁, c₂) ∈ G_x(F)`: `c'` from `exists_tendsto_conj_whittB` for `G'_x`, and
`c₁`, `c₂` contracting `T_x ∩ P_{F_W}`, `T_x ∩ P_{F''_V}` (hypothesis `hTx`).  Then
`c^k (p u) c^{-k}` and `c^k p c^{-k}` have the same limit (`IsClopen.mem_iff_of_tendsto`); BP
p. 108, for `G_x`. -/
theorem mul_mem_iff_of_isClopen_conj (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hTx : ∀ Fl : IsotropicFlag d.QW, x ∈ flagStab Fl → ∃ c : ↥(d.torusOf x),
      ∀ t ∈ d.txParabolic x Fl, ∃ L : ↥(d.torusOf x), ∀ v ∈ d.txUnip x Fl,
        Tendsto (fun k : ℕ => c ^ k * (t * v) * (c ^ k)⁻¹) atTop (𝓝 L))
    {Ωx : Set ↥d.G}
    (hΩo : IsOpen (Subtype.val ⁻¹' Ωx : Set ↥(Subgroup.centralizer {d.diag x})))
    (hΩc : IsClosed (Subtype.val ⁻¹' Ωx : Set ↥(Subgroup.centralizer {d.diag x})))
    (hΩi : ∀ g : ↥d.G, g * d.diag x = d.diag x * g → ∀ y ∈ Ωx, g * y * g⁻¹ ∈ Ωx)
    {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV} (hP : d.diag x ∈ d.whittB FW FV)
    {p : ↥d.G} (hp : p ∈ d.whittB FW FV ⊓ Subgroup.centralizer {d.diag x})
    {u : ↥d.G} (hu : u ∈ d.whittU FW FV ⊓ Subgroup.centralizer {d.diag x}) :
    p * u ∈ Ωx ↔ p ∈ Ωx := by
  have hpr : p ∈ (d.centProd hx).range := by rw [d.range_centProd hx hss]; exact hp.2
  obtain ⟨q, rfl⟩ := hpr
  obtain ⟨hq1, hq2, hq3⟩ := (centProd_mem_whittB_iff hss hP q).1 hp.1
  obtain ⟨w, hw1, hw2, hw3, rfl⟩ := exists_centProd_eq_of_mem_whittU (hx := hx) hss hP hu.1 hu.2
  obtain ⟨c', hc'⟩ :=
    exists_tendsto_conj_whittB (d.restrictFix x hx) (d.gxFlagW' hx FW) (d.gxFlagV' hx FV)
  obtain ⟨L', hL'⟩ := hc' q.1 hq1
  obtain ⟨c₁, hc₁⟩ := hTx FW hP.1
  obtain ⟨L₁, hL₁⟩ := hc₁ q.2.1 (mem_txParabolic.2 hq2)
  obtain ⟨c₂, hc₂⟩ := hTx (d.gxFlagT₂ x FV) (mem_flagStab_gxFlagT₂ hP.2)
  obtain ⟨L₂, hL₂⟩ := hc₂ q.2.2 (mem_txParabolic.2 hq3)
  set c : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)) := (c', c₁, c₂)
  -- the contraction in `G'_x × T_x × T_x`
  have hlim : ∀ w' : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)),
      w'.1 ∈ (d.restrictFix x hx).whittU (d.gxFlagW' hx FW) (d.gxFlagV' hx FV) →
      w'.2.1 ∈ d.txUnip x FW → w'.2.2 ∈ d.txUnip x (d.gxFlagT₂ x FV) →
      Tendsto (fun k : ℕ => c ^ k * (q * w') * (c ^ k)⁻¹) atTop (𝓝 (L', L₁, L₂)) :=
    fun w' h1 h2 h3 => ((hL' _ h1).prodMk_nhds ((hL₁ _ h2).prodMk_nhds (hL₂ _ h3))).congr
      fun k => rfl
  -- through `centProd`, in `G_x(F)`
  have hcz : ∀ r, d.centProd hx r ∈ Subgroup.centralizer {d.diag x} := fun r => by
    rw [← d.range_centProd hx hss]; exact ⟨r, rfl⟩
  set ψ : ↥(d.restrictFix x hx).G × (↥(d.torusOf x) × ↥(d.torusOf x)) →
      ↥(Subgroup.centralizer {d.diag x}) := fun r => ⟨d.centProd hx r, hcz r⟩
  have hψ : Continuous ψ := (d.continuous_centProd hx).subtype_mk _
  have hmem : ∀ (k : ℕ) r, ψ (c ^ k * r * (c ^ k)⁻¹) ∈
      (Subtype.val ⁻¹' Ωx : Set ↥(Subgroup.centralizer {d.diag x})) ↔ d.centProd hx r ∈ Ωx := by
    intro k r
    set g := d.centProd hx (c ^ k)
    have hg : g * d.diag x = d.diag x * g := Subgroup.mem_centralizer_singleton_iff.1 (hcz _)
    have hg' : g⁻¹ * d.diag x = d.diag x * g⁻¹ :=
      Subgroup.mem_centralizer_singleton_iff.1 ((Subgroup.centralizer _).inv_mem (hcz _))
    change d.centProd hx (c ^ k * r * (c ^ k)⁻¹) ∈ Ωx ↔ _
    rw [map_mul, map_mul, map_inv]
    refine ⟨fun h => ?_, hΩi g hg _⟩
    have := hΩi g⁻¹ hg' _ h
    rwa [show g⁻¹ * (g * d.centProd hx r * g⁻¹) * g⁻¹⁻¹ = d.centProd hx r by group] at this
  have key := IsClopen.mem_iff_of_tendsto ⟨hΩc, hΩo⟩ (a := ψ (q * w)) (b := ψ (q * 1))
    ((hψ.tendsto _).comp (hlim w hw1 hw2 hw3))
    ((hψ.tendsto _).comp (hlim 1 (Subgroup.one_mem _) (Subgroup.one_mem _) (Subgroup.one_mem _)))
    (fun k => hmem k _) (fun k => hmem k _)
  change d.centProd hx (q * w) ∈ Ωx ↔ d.centProd hx (q * 1) ∈ Ωx at key
  rwa [mul_one, map_mul] at key

/-- **Good domains at `diag x` are saturated along `U ∩ G_x`**: the hypothesis `hsat` of
`isGxStronglyCuspidal_indicator_prodFn` (`mul_mem_iff_of_isClopen_conj`; only `isOpen`,
`isClosed` and `conj_mem` of `IsGoodDomain` are used). -/
theorem IsGoodDomain.mul_mem_iff_of_mem_whittU [IsUltrametricDist F]
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hTx : ∀ Fl : IsotropicFlag d.QW, x ∈ flagStab Fl → ∃ c : ↥(d.torusOf x),
      ∀ t ∈ d.txParabolic x Fl, ∃ L : ↥(d.torusOf x), ∀ v ∈ d.txUnip x Fl,
        Tendsto (fun k : ℕ => c ^ k * (t * v) * (c ^ k)⁻¹) atTop (𝓝 L))
    {Ωx : Set ↥d.G} (hgood : IsGoodDomain d.G d.lie (d.diag x) Ωx) :
    ∀ (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV), d.diag x ∈ d.whittB FW FV →
      ¬ Subgroup.centralizer {d.diag x} ≤ d.whittB FW FV →
      ∀ p ∈ d.whittB FW FV ⊓ Subgroup.centralizer {d.diag x},
        ∀ u ∈ d.whittU FW FV ⊓ Subgroup.centralizer {d.diag x}, p * u ∈ Ωx ↔ p ∈ Ωx :=
  fun _ _ hP _ _ hp _ hu => mul_mem_iff_of_isClopen_conj hx hss hTx hgood.isOpen hgood.isClosed
    hgood.conj_mem hP hp hu

end Saturation

end GGPData

end GSpinGGP
