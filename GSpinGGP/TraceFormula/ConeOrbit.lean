/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.OpenProductHaar
import GSpinGGP.Foundations.OpenProductNhds
import GSpinGGP.GGP.CentralizerSign
import GSpinGGP.TraceFormula.ChamberConj
import GSpinGGP.TraceFormula.ConeFrame
import GSpinGGP.TraceFormula.XiIntegrableH

/-!
# The orbits `H x V` for `x` in the cone

Let `x = a g₀`, `a ∈ A(F)`, `g₀ ∈ G₀(F)`, be a point of the cone, so that `g₀⁻¹` is diagonal and
lies in the closed positive chamber of the good minimal parabolic subgroup `P̄₀` of `G₀`.

* `GGPData.FlagLeviDatum.isFull_opp`: the opposite of a full flag is full.
* `GGPData.exists_conj_mem_of_mem_cone`: `g₀⁻¹ p g₀` stays in a compact subset of `P̄₀` for
  `p ∈ P̄₀` close to `1`.
* `GGPData.exists_mul_eq_mul_of_mem_cone`: **`x V ⊆ H x D`** for a neighbourhood `V` of `1` in `G`
  and a compact subset `D` of `P̄_min`, both independent of `x` (Beuzart-Plessis, Astérisque 418,
  proof of Prop. 6.7.1(ii)).
-/

noncomputable section

open Module QuadraticMap MeasureTheory Topology
open scoped Pointwise

namespace GSpinGGP

/-- The opposite of a full flag is full. -/
theorem IsFlagSplitting.isFull_oppFlag {K V : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    {Fl : IsotropicFlag Q} {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}
    (hQ : IsNondeg Q) (hs : IsFlagSplitting Fl b wt) (h : Fl.IsFull) : (hs.oppFlag hQ).IsFull := by
  classical
  refine ⟨h.1, fun i => ?_⟩
  have hs' := hs.isFlagSplitting_oppFlag hQ
  let e : ι ≃ ι := Equiv.ofFiberEquiv (f := -wt) (g := wt) fun c =>
    (Equiv.subtypeEquivRight fun j => by simp [neg_eq_iff_eq_neg]).trans
      (Fintype.equivOfCardEq (hs.card_wt_neg hQ c))
  have he : ∀ j, wt (e j) = -wt j := fun j => Equiv.ofFiberEquiv_map _ j
  rw [IsotropicFlag.sub_eq_flagWt, hs'.finrank_flagWt_eq_card]
  refine Eq.trans ?_ (h.2 i)
  refine Eq.trans ?_ (congrArg (fun U : Submodule K V => finrank K U)
    (Fl.sub_eq_flagWt (i : Fin (Fl.len + 1)))).symm
  rw [hs.finrank_flagWt_eq_card]
  refine Fintype.card_congr (e.subtypeEquiv fun j => ?_)
  rw [he]
  rfl

/-- An element acting by a scalar on each weight space commutes with the Levi subgroup. -/
theorem IsHypFrame.IsDiag.commute_specP {K V : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    {W : Submodule K V} {n : ℕ} {e f : Fin n → V} (hF : IsHypFrame Q W e f) {a y : GSpin Q}
    {t : Fin n → Kˣ} (ha : IsHypFrame.IsDiag Q W e f a t)
    (hy : y ∈ flagLevi (Q := Q) hF.frameBasis (IsHypFrame.wt n (finrank K W))) :
    Commute (specP Q y) (specP Q a) := by
  classical
  -- `a` acts on the span of the basis vectors of the weight of `b_j` by one scalar
  have key : ∀ j, ∃ c : K, ∀ i, IsHypFrame.wt n (finrank K W) i =
      IsHypFrame.wt n (finrank K W) j → specP Q a (hF.frameBasis i) = c • hF.frameBasis i := by
    rintro (j | j | j)
    · refine ⟨1, ?_⟩
      rintro (i | i | i) hi
      · rw [IsHypFrame.frameBasis_inl, one_smul]
        exact ha.1 _ (finBasis K W i).2
      · simp [IsHypFrame.wt, IsHypFrame.frameWts] at hi; omega
      · simp [IsHypFrame.wt, IsHypFrame.frameWts] at hi; omega
    · refine ⟨t j, ?_⟩
      rintro (i | i | i) hi
      · simp [IsHypFrame.wt, IsHypFrame.frameWts] at hi; omega
      · obtain rfl : i = j := Fin.ext (by simp [IsHypFrame.wt, IsHypFrame.frameWts] at hi; omega)
        rw [IsHypFrame.frameBasis_inr]
        exact (ha.2 i).1
      · simp [IsHypFrame.wt, IsHypFrame.frameWts] at hi; omega
    · refine ⟨((t j)⁻¹ : Kˣ), ?_⟩
      rintro (i | i | i) hi
      · simp [IsHypFrame.wt, IsHypFrame.frameWts] at hi; omega
      · simp [IsHypFrame.wt, IsHypFrame.frameWts] at hi; omega
      · obtain rfl : i = j := Fin.ext (by simp [IsHypFrame.wt, IsHypFrame.frameWts] at hi; omega)
        rw [IsHypFrame.frameBasis_inr]
        exact (ha.2 i).2
  suffices h : ((specP Q y * specP Q a : V ≃ₗ[K] V) : V →ₗ[K] V) = (specP Q a * specP Q y :
      V ≃ₗ[K] V) from LinearEquiv.toLinearMap_injective h
  refine hF.frameBasis.ext fun j => ?_
  obtain ⟨c, hc⟩ := key j
  change specP Q y (specP Q a (hF.frameBasis j)) = specP Q a (specP Q y (hF.frameBasis j))
  rw [hc j rfl, map_smul]
  have hh := mem_flagLevi_iff.1 hy j
  rw [← hF.frameBasis.sum_repr (specP Q y (hF.frameBasis j)), map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  by_cases hi : IsHypFrame.wt n (finrank K W) i = IsHypFrame.wt n (finrank K W) j
  · rw [hc i hi, smul_comm]
  · rw [hh i hi, zero_smul, smul_zero, zero_smul]

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

open WeakCartan

theorem FlagLeviDatum.isFull_opp_FW {L : d.FlagLeviDatum} (h : L.FW.IsFull) : L.opp.FW.IsFull :=
  L.hsW.isFull_oppFlag d.nondeg h

theorem FlagLeviDatum.isFull_opp_FV {L : d.FlagLeviDatum} (h : L.FV.IsFull) : L.opp.FV.IsFull :=
  L.hsV.isFull_oppFlag d.nondeg_QV h

/-- The signs `(c, c') ∈ Z(F)`, `c² = c'² = 1`. -/
def signs (d : GGPData F) : Set ↥d.G :=
  (fun p : Fˣ × Fˣ => d.scalarPair p.1 p.2) '' {p | p.1 ^ 2 = 1 ∧ p.2 ^ 2 = 1}

theorem isCompact_signs : IsCompact d.signs := by
  have h : {c : Fˣ | c ^ 2 = 1}.Finite := by
    refine (Set.toFinite ({1, -1} : Set Fˣ)).subset fun c hc => ?_
    have h : (c : F) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hc, Units.val_one]
    rcases mul_self_eq_one_iff.1 ((pow_two _).symm.trans h) with h | h
    · exact Or.inl (Units.ext h)
    · exact Or.inr (Units.ext (by simpa using h))
  exact ((h.prod h).image _).isCompact

/-- **Conjugation of `P` by an element of the chamber that commutes with `M` up to signs**:
`m p m⁻¹` stays in a compact subset of `P` for `p ∈ P` close to `1`. -/
theorem FlagLeviDatum.exists_conj_mem_of_mem_chamber (L : d.FlagLeviDatum) (hW : L.FW.IsFull)
    (hV : L.FV.IsFull) :
    ∃ V ∈ 𝓝 (1 : ↥d.G), ∃ D : Set ↥d.G, IsCompact D ∧ D ⊆ L.P ∧ ∀ m : ↥L.M, L.InChamber m →
      (∀ y ∈ L.M, ∃ z ∈ d.signs, (m : ↥d.G) * y * (m : ↥d.G)⁻¹ = z * y) →
      ∀ p ∈ L.P, p ∈ V → (m : ↥d.G) * p * (m : ↥d.G)⁻¹ ∈ D := by
  obtain ⟨B, hBc, hB1⟩ := exists_compact_mem_nhds (1 : ↥d.G)
  -- the unipotent part, by equicontinuity for the opposite parabolic subgroup
  obtain ⟨V₁, hV₁, h₁⟩ := L.opp.exists_nhds_conj_mem_of_mem_chamber (L.isFull_opp_FW hW)
    (L.isFull_opp_FV hV) hB1
  -- products of elements of `M` and `U` close to `1` fill a neighbourhood of `1` in `P`
  have hPc : IsClosed (L.P : Set ↥d.G) := d.isClosed_whittB _ _
  have : LocallyCompactSpace ↥L.P := hPc.locallyCompactSpace
  have hprod : ((L.M.subgroupOf L.P : Set ↥L.P) * (L.U.subgroupOf L.P : Set ↥L.P)) = Set.univ :=
    L.isLevi.isComplement'.mul_eq
  have h2 := Subgroup.inter_mul_inter_mem_nhds_one (H := L.M.subgroupOf L.P)
    (B := L.U.subgroupOf L.P) (L.isLevi.isClosed.preimage continuous_subtypeVal)
    ((d.isClosed_whittU _ _).preimage continuous_subtypeVal)
    (by rw [hprod]; exact isOpen_univ)
    (continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (show B ∩ V₁ ∈ 𝓝 ((1 : ↥L.P) : ↥d.G) from Filter.inter_mem hB1 hV₁))
  rw [nhds_subtype_eq_comap] at h2
  obtain ⟨V, hV1, hVsub⟩ := Filter.mem_comap.1 h2
  refine ⟨V, hV1, (d.signs * B * B) ∩ L.P, ((isCompact_signs.mul hBc).mul hBc).inter_right hPc,
    Set.inter_subset_right, fun m hm hs p hp hpV => ⟨?_, ?_⟩⟩
  · obtain ⟨y, ⟨hy, hyB⟩, u, ⟨hu, huB⟩, e⟩ := hVsub (a := ⟨p, hp⟩) hpV
    have e' : p = y * u := congrArg Subtype.val e.symm
    obtain ⟨z, hz, hzy⟩ := hs y hy
    have h3 := h₁ ⟨(m : ↥d.G)⁻¹, L.opp_M.symm ▸ L.M.inv_mem m.property⟩ (InChamber.opp_inv L hm) u
      (L.opp_opp_U.symm ▸ hu) huB.2
    rw [inv_inv] at h3
    refine ⟨z * y, ⟨z, hz, y, hyB.1, rfl⟩, _, h3, ?_⟩
    change z * y * (m * u * (m : ↥d.G)⁻¹) = _
    rw [← hzy, e']; group
  · exact mul_mem (mul_mem (L.isLevi.le m.2) hp) (inv_mem (L.isLevi.le m.2))

/-- `U ⊆ H` for the unipotent radical `U ≃ N` of `P = GSpin(W) × P_V`. -/
theorem mem_H_of_mem_flagLeviZ_U {u : ↥d.G} (hu : u ∈ d.flagLeviZ.U) : u ∈ d.H := by
  have h := congrArg Subtype.val (d.equivU.apply_symm_apply ⟨u, hu⟩)
  rw [← show d.inr (d.equivU.symm ⟨u, hu⟩) = u from h]
  exact d.inr_mem_H (d.equivU.symm ⟨u, hu⟩).2

/-- `H₀ = GSpin(W)`: the group `H` of the datum `(W, V₀)`. -/
theorem eq_diag_of_mem_base_H {h : ↥d.base.G} (hh : h ∈ d.base.H) :
    h = d.base.diag (d.base.fst h) := by
  have h1 := congrArg (Subtype.val : ↥d.base.H → ↥d.base.G) (d.base.diagToH_mul_inrToH ⟨h, hh⟩)
  rw [d.base.eq_one_of_mem_N_of_r_eq_zero rfl ⟨d.base.nPart h, hh⟩, map_one, mul_one] at h1
  exact h1.symm

/-- `H₀ ⊆ H`. -/
theorem baseToG_mem_H {h : ↥d.base.G} (hh : h ∈ d.base.H) : d.baseToG h ∈ d.H := by
  rw [eq_diag_of_mem_base_H hh, d.baseToG_diag]
  exact d.diag_mem_H _

/-- `x⁻¹ v x = g₀⁻¹ v g₀` for `x = a g₀` and `v ∈ G₀(F)`. -/
theorem conj_baseToG_eq {x a : ↥d.G} {g₀ : ↥d.base.G} {τ : Fin d.r → Fˣ} (ha₁ : (d.Pbar a).1 = 1)
    (ha₂ : ((d.Pbar a).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ) (hxa : x = a * d.baseToG g₀)
    (v : ↥d.base.G) : x⁻¹ * d.baseToG v * x = d.baseToG (g₀⁻¹ * v * g₀) := by
  rw [hxa, map_mul, map_mul, map_inv, mul_inv_rev]
  calc _ = (d.baseToG g₀)⁻¹ * a⁻¹ * (d.baseToG v * a) * d.baseToG g₀ := by group
    _ = _ := by rw [← (commute_baseToG ha₁ ha₂ v).eq]; group

section Cone

variable {n l : ℕ} {b : Module.Basis (Fin n) F d.V0} (hb : IsOrthoBasis d.Q0 b)
  (hf : IsFrame d.Q0 b (d.Q0 d.z00) l) (h0 : ∀ h, b ⟨0, h⟩ = d.z00)

/-- **`g₀⁻¹ p g₀` is bounded for `p ∈ P̄₀` close to `1`**, uniformly in the points `x = a g₀` of the
cone. -/
theorem exists_conj_mem_of_mem_cone :
    ∃ V ∈ 𝓝 (1 : ↥d.base.G), ∃ D : Set ↥d.base.G, IsCompact D ∧
      D ⊆ baseP (isHypFrame_coneV hb hf) (coneFW hb hf h0) ∧
      ∀ x ∈ d.cone hb hf, ∀ (a : ↥d.G) (g₀ : ↥d.base.G) (τ : Fin d.r → Fˣ), (d.Pbar a).1 = 1 →
        ((d.Pbar a).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ → x = a * d.baseToG g₀ →
        ∀ p ∈ baseP (isHypFrame_coneV hb hf) (coneFW hb hf h0), p ∈ V → g₀⁻¹ * p * g₀ ∈ D := by
  obtain ⟨V, hV, D, hD, hDP, h⟩ := (coneLevi hb hf h0).exists_conj_mem_of_mem_chamber
    (isFull_coneLevi_FW hb hf h0) (isFull_coneLevi_FV hb hf h0)
  refine ⟨V, hV, D, hD, hDP, fun x hx a g₀ τ ha₁ ha₂ hxa p hp hpV => ?_⟩
  obtain ⟨hg, hch⟩ := inChamber_of_mem_cone h0 hx ha₁ ha₂ hxa
  obtain ⟨s, t, hs, ht, h1, h2⟩ := exists_isDiag_of_mem_cone h0 hx ha₁ ha₂ hxa
  have h3 := h ⟨g₀⁻¹, hg⟩ hch (fun y hy => ?_) p hp hpV
  · rwa [inv_inv] at h3
  · obtain ⟨c, hc, e⟩ := CentralizerSign.exists_conj_eq_smul d.nondeg
      (h1.commute_specP (isHypFrame_coneW hb hf h0) hy.1).symm
    obtain ⟨c', hc', e'⟩ := CentralizerSign.exists_conj_eq_smul d.base.nondeg_QV
      (h2.commute_specP (isHypFrame_coneV hb hf) hy.2).symm
    refine ⟨d.base.scalarPair c c', ⟨(c, c'), ⟨hc, hc'⟩, rfl⟩, d.base.G_ext ?_ ?_⟩
    · simp only [map_mul, map_inv] at e ⊢
      exact e
    · simp only [map_mul, map_inv] at e' ⊢
      exact e'

/-- **`x V ⊆ H x D`** with `V` a neighbourhood of `1` in `G` and `D ⊆ P̄_min` compact, for all `x`
in the cone. -/
theorem exists_mul_eq_mul_of_mem_cone (I : IwasawaPair ↥d.base.G) :
    ∃ V ∈ 𝓝 (1 : ↥d.G), ∃ D : Set ↥d.G, IsCompact D ∧
      D ⊆ jointP (isHypFrame_coneV hb hf) (coneFW hb hf h0) ∧
      ∀ x ∈ d.cone hb hf, ∀ (a : ↥d.G) (g₀ : ↥d.base.G) (τ : Fin d.r → Fˣ), (d.Pbar a).1 = 1 →
        ((d.Pbar a).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ → x = a * d.baseToG g₀ →
        ∀ c ∈ V, ∃ h ∈ d.H, ∃ y ∈ D, x * c = h * x * y := by
  have : SecondCountableTopology ↥d.base.G := secondCountableTopology_G_localField d.base
  set P := jointP (isHypFrame_coneV hb hf) (coneFW hb hf h0)
  set P₀ := baseP (isHypFrame_coneV hb hf) (coneFW hb hf h0)
  set L := coneLevi hb hf h0
  obtain ⟨V₁, hV₁, D₁, hD₁, hD₁P, h₁⟩ := exists_conj_mem_of_mem_cone hb hf h0
  have hP₀c : IsClosed (P₀ : Set ↥d.base.G) := d.base.isClosed_whittB _ _
  have hPc : IsClosed (P : Set ↥d.G) := d.isClosed_whittB _ _
  -- `(H₀ ∩ V₁) (P̄₀ ∩ V₁)` contains the conjugates by `g₀` of the small elements of the opposite
  -- unipotent radical `U₀`
  have hV₂ := Subgroup.inter_mul_inter_mem_nhds_one d.base.isClosed_H_in_G hP₀c
    (isOpen_baseH_mul_baseP hb hf h0) hV₁
  obtain ⟨V₃, hV₃, h₃⟩ := L.exists_nhds_conj_mem_of_mem_chamber (isFull_coneLevi_FW hb hf h0)
    (isFull_coneLevi_FV hb hf h0) hV₂
  -- the elements of `GSpin(W)` close to `1` lie in `(U₀ ∩ V₃) (P̄₀ ∩ B₀)`
  obtain ⟨B₀, hB₀c, hB₀⟩ := exists_compact_mem_nhds (1 : ↥d.base.G)
  have hV₄ := Subgroup.inter_mul_inter_mem_nhds_one (d.base.isClosed_whittU _ _) hP₀c
    (GSpinGGP.isOpen_mul_comm (L.isOpen_P_mul_opp_U I)) (Filter.inter_mem hV₃ hB₀)
  have hV₅ := ((continuous_diag d.base).comp d.continuous_fst).continuousAt.preimage_mem_nhds
    (x := (1 : ↥d.G)) (by simpa using hV₄)
  -- the elements of `G` close to `1` lie in `(H ∩ V₅) (P̄ ∩ B)`
  obtain ⟨B, hBc, hB⟩ := exists_compact_mem_nhds (1 : ↥d.G)
  have hV := Subgroup.inter_mul_inter_mem_nhds_one d.isClosed_H_in_G hPc
    (isOpen_H_mul_jointP hb hf h0) (Filter.inter_mem hV₅ hB)
  refine ⟨_, hV, d.baseToG '' (D₁ * ((P₀ : Set ↥d.base.G) ∩ B₀)) * ((P : Set ↥d.G) ∩ B),
    ((hD₁.mul (hB₀c.inter_left hP₀c)).image d.isClosedEmbedding_baseToG.continuous).mul
      (hBc.inter_left hPc), ?_, ?_⟩
  · rintro _ ⟨_, ⟨_, ⟨q, hq, q', hq', rfl⟩, rfl⟩, p, hp, rfl⟩
    exact mul_mem ((baseToG_mem_jointP_iff _ _ _).2 (mul_mem (hD₁P hq) hq'.1)) hp.1
  · rintro x hx a g₀ τ ha₁ ha₂ hxa _ ⟨h, ⟨hh, hhV, -⟩, p, ⟨hp, -, hpB⟩, rfl⟩
    -- `h = n h₀` with `h₀ = ū q ∈ U₀ P̄₀`, and `g₀ ū g₀⁻¹ = h₁ q₁ ∈ H₀ P̄₀`
    obtain ⟨n', hn', e⟩ := exists_inr_mul_diag hh
    obtain ⟨u, ⟨hu, huV, -⟩, q, ⟨hq, -, hqB⟩, e₁⟩ := hhV
    obtain ⟨hg, hch⟩ := inChamber_of_mem_cone h0 hx ha₁ ha₂ hxa
    obtain ⟨h₁', ⟨hh₁, -⟩, q₁, ⟨hq₁, hq₁V⟩, e₂⟩ := h₃ ⟨g₀⁻¹, hg⟩ hch u hu huV
    have hxM : x ∈ d.flagLeviZ.M :=
      hxa ▸ mul_mem (mem_flagLeviZ_of_torusZ ha₂) (d.baseToG_mem g₀)
    have hn₁ := mem_H_of_mem_flagLeviZ_U
      (d.flagLeviZ.conj_mem_U ⟨x, hxM⟩ (inr_mem_flagLeviZ_U hn'))
    have hd₁ := h₁ x hx a g₀ τ ha₁ ha₂ hxa q₁ hq₁ hq₁V
    refine ⟨x * d.inr n' * x⁻¹ * d.baseToG h₁', mul_mem hn₁ (baseToG_mem_H hh₁),
      d.baseToG (g₀⁻¹ * q₁ * g₀ * q) * p, ⟨_, ⟨_, ⟨_, hd₁, q, ⟨hq, hqB⟩, rfl⟩, rfl⟩, p, ⟨hp, hpB⟩,
        rfl⟩, ?_⟩
    have e₃ : g₀ * d.base.diag (d.fst h) = h₁' * (g₀ * (g₀⁻¹ * q₁ * g₀ * q)) := by
      have e₁' : u * q = d.base.diag (d.fst h) := e₁
      have e₂' : h₁' * q₁ = (g₀⁻¹)⁻¹ * u * g₀⁻¹ := e₂
      calc g₀ * d.base.diag (d.fst h) = (g₀⁻¹)⁻¹ * u * g₀⁻¹ * (g₀ * q) := by rw [← e₁']; group
        _ = _ := by rw [← e₂']; group
    have e₄ : x * d.diag (d.fst h) = d.baseToG h₁' * x * d.baseToG (g₀⁻¹ * q₁ * g₀ * q) := by
      rw [← d.baseToG_diag, hxa, mul_assoc a, ← map_mul, e₃, map_mul, map_mul, ← mul_assoc a,
        (commute_baseToG ha₁ ha₂ h₁').eq]
      simp only [mul_assoc]
    change x * (h * p) = _
    calc x * (h * p) = x * d.inr n' * x⁻¹ * (x * d.diag (d.fst h)) * p := by
          conv_lhs => rw [e]
          group
      _ = _ := by rw [e₄]; group

end Cone

end GGPData

end GSpinGGP
