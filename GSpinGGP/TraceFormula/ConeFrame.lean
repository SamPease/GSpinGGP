/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.ConeTorus
import GSpinGGP.TraceFormula.XiBase

/-!
# The cone `A_G A₀⁺ A(F)` and the good minimal parabolic subgroups

Let `b` be an orthogonal basis of `V₀` with `b₀ = z₀` adapted to a maximal hyperbolic frame. It
gives the good minimal parabolic subgroups `P̄_min ⊆ G` and `P̄₀ = P̄_min ∩ G₀ ⊆ G₀` (Thesis Prop.
8.1.1(i)), here in the form `jointP`, `baseP` of the hyperbolic frames of `W` and `V₀`.

* `GGPData.isOpen_H_mul_jointP`, `GGPData.isOpen_baseH_mul_baseP`: `H P̄_min` is open in `G` and
  `H₀ P̄₀` is open in `G₀`.
* `GGPData.coneLevi`: the Levi datum of `P̄₀ ⊆ G₀` for the two frames.
* `GGPData.exists_isDiag_of_mem_cone`, `GGPData.inChamber_of_mem_cone`: if `x = a g₀` lies in the
  cone, `a ∈ A(F)`, `g₀ ∈ G₀(F)`, then `g₀⁻¹` is diagonal in the two frames and lies in the closed
  positive chamber of `P̄₀`.
-/

noncomputable section

open Module QuadraticMap MeasureTheory Topology
open scoped Pointwise

namespace GSpinGGP

/-- Reversing a hyperbolic frame. -/
theorem IsHypFrame.comp_rev {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {W : Submodule K V} {n : ℕ} {e f : Fin n → V}
    (hF : IsHypFrame Q W e f) : IsHypFrame Q W (e ∘ Fin.rev) (f ∘ Fin.rev) where
  polar_ee _ _ := hF.polar_ee _ _
  polar_ff _ _ := hF.polar_ff _ _
  polar_ef i j := by simp only [Function.comp_apply, hF.polar_ef, Fin.rev_inj]
  mem_iff v := (hF.mem_iff v).trans Fin.rev_surjective.forall

/-- The stabilizer of the flag `⟨v₀⟩ ⊂ ⟨v₀, v₁⟩ ⊂ ⋯`. -/
theorem mem_flagStab_ofFamily_iff {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V} {k : ℕ} {v : Fin k → V}
    {hv : LinearIndependent K v} {hiso : IsTotallyIsotropic Q (Submodule.span K (Set.range v))}
    {g : GSpin Q} : g ∈ flagStab (IsotropicFlag.ofFamily v hv hiso) ↔
      ∀ j : Fin k, specP Q g (v j) ∈ Submodule.span K (v '' {i | i ≤ j}) := by
  refine ⟨fun hg j => ?_, mem_flagStab_ofFamily⟩
  have e : Set.range (v ∘ Fin.castLE (Fin.is_le (⟨j + 1, by omega⟩ : Fin (k + 1)))) =
      v '' {i | i ≤ j} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, Fin.le_def.2 (Nat.lt_succ_iff.1 i.2), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, Nat.lt_succ_iff.2 (Fin.le_def.1 hi)⟩, rfl⟩
  rw [← e]
  refine mem_flagStab_iff.1 hg ⟨j + 1, by change _ < k + 1; omega⟩ (v j) ?_
  exact Submodule.subset_span ⟨⟨j, Nat.lt_succ_self _⟩, rfl⟩

/-- **`P ∩ P̄ = M`**: an element stabilizing a flag and its opposite lies in the Levi subgroup. -/
theorem IsFlagSplitting.mem_flagLevi_of_mem_oppFlag {K V : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    {Fl : IsotropicFlag Q} {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}
    (hQ : IsNondeg Q) (hs : IsFlagSplitting Fl b wt) {g : GSpin Q} (hg : g ∈ flagStab Fl)
    (hg' : g ∈ flagStab (hs.oppFlag hQ)) : g ∈ flagLevi (Q := Q) b wt := by
  refine mem_flagLevi_iff.2 fun j i hij => ?_
  have hs' := hs.isFlagSplitting_oppFlag hQ
  rcases lt_or_gt_of_ne hij with h | h
  · exact hs.repr_eq_zero _ _ (flagStab_mapsTo_flagWt hg _ (hs.mem j)) i h
  · exact hs'.repr_eq_zero _ _ (flagStab_mapsTo_flagWt hg' _ (hs'.mem j)) i (neg_lt_neg h)

namespace GGPData

/-- `U ∩ P̄ = 1`. -/
theorem FlagLeviDatum.eq_one_of_mem_U_of_mem_opp_P {F : Type} [NontriviallyNormedField F]
    [PAdicField F] {d : GGPData F} (L : d.FlagLeviDatum) {u : ↥d.G} (hu : u ∈ L.U)
    (hu' : u ∈ L.opp.P) : u = 1 := by
  have key : ∀ {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      {Q : QuadraticForm F V} (hQ : IsNondeg Q) {Fl : IsotropicFlag Q} {ι : Type} [Fintype ι]
      {b : Basis ι F V} {wt : ι → ℤ} (hs : IsFlagSplitting Fl b wt) {g : GSpin Q},
      g ∈ flagUnip Fl → g ∈ flagStab (hs.oppFlag hQ) → g = 1 := by
    intro V _ _ _ Q hQ Fl ι _ b wt hs g hg hg'
    exact Subgroup.mem_bot.1 (hs.flagLevi_inf_flagUnip hQ ▸
      Subgroup.mem_inf.2 ⟨hs.mem_flagLevi_of_mem_oppFlag hQ (flagUnip_le_flagStab _ hg) hg', hg⟩)
  exact d.G_ext ((key d.nondeg L.hsW hu.1 hu'.1).trans (map_one _).symm)
    ((key d.nondeg_QV L.hsV hu.2 hu'.2).trans (map_one _).symm)

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

open WeakCartan

variable {n l : ℕ} {b : Module.Basis (Fin n) F d.V0} (hb : IsOrthoBasis d.Q0 b)
  (hf : IsFrame d.Q0 b (d.Q0 d.z00) l) (h0 : ∀ h, b ⟨0, h⟩ = d.z00)

/-! ## 1. The frames and the open orbits -/

include hb in
/-- The frame of `V₀`, in the order in which `jointP` uses it. -/
theorem isHypFrame_coneV : IsHypFrame d.Q0 (pairCompl b l 0) (pairE hf 0 ∘ Fin.rev)
    (pairF hf 0 ∘ Fin.rev) := (isHypFrame_pair hb hf 0).comp_rev

include hb h0 in
/-- The frame of `W`. -/
theorem isHypFrame_coneW : IsHypFrame d.QW (orthFrame d.QW (eW hf) (fW hf)) (eW hf ∘ Fin.rev)
    (fW hf ∘ Fin.rev) := (isHypFrame_W hb hf h0).comp_rev

/-- The flag of `W`: `⟨u′₁⟩ ⊂ ⟨u′₁, u′₂⟩ ⊂ ⋯`. -/
abbrev coneFW : IsotropicFlag d.QW := (isHypFrame_coneW hb hf h0).flag d.nondeg

theorem isFull_coneFW : (coneFW hb hf h0).IsFull :=
  (isHypFrame_coneW hb hf h0).isFull_flag d.nondeg
    fun x hx => Subtype.ext (aniso_W hb hf h0 x.2 hx)

private theorem image_comp_rev {V : Type*} {k : ℕ} (e : Fin k → V) (i : Fin k) :
    (e ∘ Fin.rev) '' {l | i.rev ≤ l} = e '' {l | l ≤ i} := by
  rw [Set.image_comp]
  congr 1
  ext j
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact Fin.rev_le_rev.1 (by rwa [Fin.rev_rev]),
    fun h => ⟨j.rev, Fin.rev_le_rev.2 h, Fin.rev_rev j⟩⟩

theorem whittB_flagW_flagV_le : d.whittB (flagW hb hf h0) (flagV hb hf h0) ≤
    jointP (isHypFrame_coneV hb hf) (coneFW hb hf h0) := by
  rintro g ⟨h1, h2⟩
  replace h1 : d.fst g ∈ flagStab (flagW hb hf h0) := h1
  replace h2 : d.snd g ∈ flagStab (flagV hb hf h0) := h2
  replace h1 := mem_flagStab_ofFamily_iff.1 h1
  replace h2 := mem_flagStab_ofFamily_iff.1 h2
  refine ⟨(IsHypFrame.mem_flagStab_flag_iff _ _).2 fun i => ?_,
    (IsHypFrame.mem_flagStab_flag_iff _ _).2 fun i => ?_⟩
  · have := h1 i.rev
    rwa [← image_comp_rev, Fin.rev_rev] at this
  · -- the joint frame is `eV` in reverse order
    have e : ∀ j, jointE (pairE hf 0 ∘ Fin.rev) j =
        eV hf (Fin.cast (Nat.add_comm _ _) j.rev) := fun j => by
      induction j using Fin.addCases with
      | left j =>
        rw [jointE, Fin.append_left, eV_of_ge hf (by simp; omega)]
        simp only [Function.comp_apply]
        congr 2
        exact Fin.ext (by simp; omega)
      | right j =>
        rw [jointE, Fin.append_right, eV_of_lt hf (by simp; omega)]
        simp only [Function.comp_apply]
        congr 1
        exact Fin.ext (by simp; omega)
    have h3 := h2 (Fin.cast (Nat.add_comm _ _) i.rev)
    change specP d.QV (d.snd g) _ ∈ _
    rw [e]
    refine Submodule.span_mono ?_ h3
    rintro _ ⟨j, hj, rfl⟩
    refine ⟨(Fin.cast (Nat.add_comm _ _) j).rev, ?_, ?_⟩
    · have := Fin.le_def.1 hj
      simp only [Set.mem_ofPred_eq, Fin.le_def, Fin.val_rev, Fin.val_cast] at this ⊢
      omega
    · rw [e]; congr 1; exact Fin.ext (by simp)

/-- **`H P̄_min` is open in `G`**. -/
theorem isOpen_H_mul_jointP : IsOpen ((d.H : Set ↥d.G) *
    (jointP (isHypFrame_coneV hb hf) (coneFW hb hf h0) : Set ↥d.G)) :=
  (isOpen_and_haar_compl_eq_zero_of_whittB_le (whittB_flagW_flagV_le hb hf h0)
    (isOpen_H_mul_whittB hb hf h0) (haar_H_mul_whittB_compl_eq_zero hb hf h0)).1

/-- `H = GSpin(W) ⋉ N`, in the order `n h₀`. -/
theorem exists_inr_mul_diag {h : ↥d.G} (hh : h ∈ d.H) :
    ∃ n ∈ d.N, h = d.inr n * d.diag (d.fst h) := by
  have hn : d.nPart h ∈ d.N := hh
  refine ⟨d.incl (d.fst h) * d.nPart h * (d.incl (d.fst h))⁻¹,
    flagUnip_conj (d.incl_mem_flagStab _) hn, d.G_ext ?_ ?_⟩
  · rw [map_mul]; exact (one_mul _).symm
  · rw [map_mul]
    change d.snd h = d.incl (d.fst h) * d.nPart h * (d.incl (d.fst h))⁻¹ * d.incl (d.fst h)
    rw [inv_mul_cancel_right]
    exact (mul_inv_cancel_left _ _).symm

section Orbit

variable {n' : ℕ} {W' : Submodule F d.V0} {e f : Fin n' → d.V0}
  (hF : IsHypFrame d.Q0 W' e f) (FW : IsotropicFlag d.QW)

theorem inr_mem_flagLeviZ_U {n : GSpin d.QV} (hn : n ∈ d.N) : d.inr n ∈ d.flagLeviZ.U :=
  ⟨one_mem (flagUnip d.flagLeviZ.FW), hn⟩

/-- **`H ∩ P̄₁ = H₀ ∩ P̄₁`** for the minimal parabolic subgroup `P̄₁` of a joint frame, more
generally `H p ∩ M ⊆ H₀ p` for `p ∈ P̄₁`: if `h p ∈ M` then `h ∈ H₀`. -/
theorem eq_diag_of_mul_mem_flagLeviZ {h p : ↥d.G} (hh : h ∈ d.H) (hp : p ∈ jointP hF FW)
    (hm : h * p ∈ d.flagLeviZ.M) : h = d.diag (d.fst h) := by
  obtain ⟨n, hn, e⟩ := exists_inr_mul_diag hh
  have h1 : d.inr n = h * p * p⁻¹ * (d.diag (d.fst h))⁻¹ := by
    rw [mul_inv_cancel_right]; exact eq_mul_inv_of_mul_eq e.symm
  have h2 : d.diag (d.fst h) ∈ d.flagLeviZ.M := d.baseToG_diag (d.fst h) ▸ d.baseToG_mem _
  have hM := d.flagLeviZ.opp.isLevi.le
  have h3 : d.inr n ∈ d.flagLeviZ.opp.P := by
    rw [h1]
    exact mul_mem (mul_mem (hM (d.flagLeviZ.opp_M.symm ▸ hm)) (inv_mem (jointP_le hF FW hp)))
      (inv_mem (hM (d.flagLeviZ.opp_M.symm ▸ h2)))
  have h4 : d.inr n = 1 := d.flagLeviZ.eq_one_of_mem_U_of_mem_opp_P (inr_mem_flagLeviZ_U hn) h3
  rwa [h4, one_mul] at e

/-- `G₀ ∩ H P̄₁ = H₀ (G₀ ∩ P̄₁)`. -/
theorem exists_diag_mul_of_baseToG_eq {g : ↥d.base.G} {h p : ↥d.G} (hh : h ∈ d.H)
    (hp : p ∈ jointP hF FW) (hg : d.baseToG g = h * p) :
    ∃ q ∈ baseP hF FW, g = d.base.diag (d.fst h) * q := by
  have h1 := eq_diag_of_mul_mem_flagLeviZ hF FW hh hp (hg ▸ d.baseToG_mem g)
  rw [← d.baseToG_diag] at h1
  refine ⟨(d.base.diag (d.fst h))⁻¹ * g, ?_, (mul_inv_cancel_left _ _).symm⟩
  rw [← baseToG_mem_jointP_iff, map_mul, map_inv, ← h1, hg, inv_mul_cancel_left]
  exact hp

end Orbit

/-- `H₀ = GSpin(W)` is `H` for the datum `(W, V₀)`. -/
theorem diag_mem_base_H (w : GSpin d.QW) : d.base.diag w ∈ d.base.H :=
  d.base.diag_mem_H w

include h0 in
/-- **`H₀ P̄₀` is open in `G₀`**: it is `G₀ ∩ H P̄_min`. -/
theorem isOpen_baseH_mul_baseP : IsOpen ((d.base.H : Set ↥d.base.G) *
    (baseP (isHypFrame_coneV hb hf) (coneFW hb hf h0) : Set ↥d.base.G)) := by
  have h := (isOpen_H_mul_jointP hb hf h0).preimage d.isClosedEmbedding_baseToG.continuous
  refine isOpen_subgroup_mul_of_mem_nhds_one _ _ (Filter.mem_of_superset (h.mem_nhds ?_) ?_)
  · exact ⟨1, one_mem _, 1, one_mem _, by rw [map_one]; exact one_mul _⟩
  · rintro g ⟨x, hx, p, hp, e⟩
    obtain ⟨q, hq, rfl⟩ := exists_diag_mul_of_baseToG_eq _ _ hx hp e.symm
    exact ⟨_, diag_mem_base_H _, q, hq, rfl⟩

/-! ## 2. The Levi datum of `P̄₀` and the chamber -/

/-- The Levi datum of `P̄₀ ⊆ G₀` for the frames of `W` and `V₀`. -/
def coneLevi : d.base.FlagLeviDatum :=
  d.base.frameLevi (isHypFrame_coneW hb hf h0) (isHypFrame_coneV hb hf)

theorem coneLevi_P : (coneLevi hb hf h0).P =
    baseP (isHypFrame_coneV hb hf) (coneFW hb hf h0) := rfl

theorem isFull_coneLevi_FW : (coneLevi hb hf h0).FW.IsFull := isFull_coneFW hb hf h0

include hb hf in
/-- `V₀` splits the frame off an anisotropic space. -/
theorem anisotropic_pairCompl : (d.Q0.restrict (pairCompl b l 0)).Anisotropic := by
  intro x hx
  have hxc := (Basis.mem_span_image b).1 (show (x : d.V0) ∈ Submodule.span F _ from x.2)
  refine Subtype.ext (hf.anisotropic hb (fun i hi => ?_) hx)
  by_contra hne
  have := hxc (Finsupp.mem_support_iff.mpr hne)
  simp only [Set.mem_ofPred_eq, numPairs] at this
  omega

theorem isFull_coneLevi_FV : (coneLevi hb hf h0).FV.IsFull :=
  (isHypFrame_coneV hb hf).isFull_flag d.base.nondeg_QV (anisotropic_pairCompl hb hf)

/-- The coordinates of the frame in reverse order. -/
private def revCoord {j : ℕ} {ts : List Fˣ} (h : ts.length = numPairs l j) :
    Fin (numPairs l j) → Fˣ := fun i => ts[(i.rev : ℕ)]'(i.rev.2.trans_eq h.symm)

private theorem rel_revCoord {j : ℕ} {ts : List Fˣ} (h : InChamber n l j ts) (i k) (hik : i < k) :
    ‖(revCoord h.1 k : F)‖ ≤ ‖(revCoord h.1 i : F)‖ ∧
      ‖(revCoord h.1 k : F)‖ * ‖(revCoord h.1 i : F)‖ ≤ 1 := by
  have := h.rel_of_lt (k := k.rev) (m := i.rev) (Fin.rev_lt_rev.2 hik) (i.rev.2.trans_eq h.1.symm)
  rwa [norm_mul] at this

variable {hb hf} {x a : ↥d.G} {g₀ : ↥d.base.G} {τ : Fin d.r → Fˣ}

/-- **The `G₀`-component of a point of the cone**: if `x = a g₀` with `a ∈ A(F)`, then `g₀⁻¹` is
diagonal in the frames of `W` and `V₀`, with coordinates in the contracting chambers. -/
theorem exists_isDiag_of_mem_cone (h0 : ∀ h, b ⟨0, h⟩ = d.z00) (hx : x ∈ d.cone hb hf)
    (ha₁ : (d.Pbar a).1 = 1)
    (ha₂ : ((d.Pbar a).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ) (hxa : x = a * d.baseToG g₀) :
    ∃ (s t : List Fˣ) (hs : InChamber n l 1 s) (ht : InChamber n l 0 t),
      IsHypFrame.IsDiag d.QW (orthFrame d.QW (eW hf) (fW hf)) (eW hf ∘ Fin.rev) (fW hf ∘ Fin.rev)
        (d.base.fst g₀⁻¹) (revCoord hs.1) ∧
      IsHypFrame.IsDiag d.Q0 (pairCompl b l 0) (pairE hf 0 ∘ Fin.rev) (pairF hf 0 ∘ Fin.rev)
        (d.base.snd g₀⁻¹) (revCoord ht.1) := by
  obtain ⟨s, t, τ', hs, ht, h1, h2⟩ := hx
  -- the components of `g₀⁻¹`
  have e1 : ∀ w, (specP d.QW (d.base.fst g₀⁻¹) w, (0 : Fin (2 * 0 + 1) → F)) =
      multiTorus hb hf 1 s (w, 0) := fun w => by
    have h3 : specP d.QW (d.fst x) = specP d.QW (d.base.fst g₀) := by
      rw [hxa, map_mul, map_mul, show specP d.QW (d.fst a) = 1 from congrArg Subtype.val ha₁,
        one_mul]
      rfl
    have h4 : (multiTorus hb hf 1 s) = d.base.extZ (specP d.QW (d.base.fst g₀⁻¹)) := by
      rw [map_inv, map_inv, map_inv, ← h3, ← inv_eq_iff_eq_inv]
      exact h1.symm
    rw [h4]; rfl
  have e2 : ∀ v : d.V0, specP d.Q0 (d.base.snd g₀⁻¹) v = multiTorus hb hf 0 t v := fun v => by
    have h3 : d.torusZ τ * d.extV0 (specP d.Q0 (d.base.snd g₀)) =
        d.torusZ τ' * d.extV0 (multiTorus hb hf 0 t)⁻¹ := by
      rw [← h2, hxa, ← ha₂]
      exact (congrArg (specP d.QV (d.snd a) * ·) (d.specP_inclV0 _).symm).trans
        (map_mul (specP d.QV) _ _).symm
    have h4 : ∀ u : d.V0, specP d.Q0 (d.base.snd g₀) u = (multiTorus hb hf 0 t)⁻¹ u := fun u => by
      have h5 := congrArg (fun φ : d.V ≃ₗ[F] d.V => d.pi0 (φ (d.iota0 u))) h3
      simpa only [mul_apply_eq_comp, extV0_iota0, torusZ_iota0, pi0_iota0] using h5
    have h5 : specP d.Q0 (d.base.snd g₀) = (multiTorus hb hf 0 t)⁻¹ := LinearEquiv.ext h4
    rw [map_inv, map_inv, h5, inv_inv]
  refine ⟨s, t, hs, ht, ⟨fun w hw => ?_, fun i => ⟨?_, ?_⟩⟩, ⟨fun v hv => ?_, fun i => ⟨?_, ?_⟩⟩⟩
  · have hw' : ((w, 0) : d.V0) ∈ pairCompl b l 1 := by
      rw [(isHypFrame_pair hb hf 1).mem_iff]
      intro i
      rw [← inl_eW hb hf h0, ← inl_fW hb hf h0, polar_Q0_of_snd rfl, polar_Q0_of_snd rfl]
      exact hw i
    exact congrArg Prod.fst ((e1 w).trans ((multiTorus_mem_hypTorus hb hf 1 s).1 _ hw'))
  · have h3 := e1 (eW hf i.rev)
    rw [inl_eW hb hf h0, multiTorus_apply_pairE hb hf hs.1, ← inl_eW hb hf h0] at h3
    exact congrArg Prod.fst h3
  · have h3 := e1 (fW hf i.rev)
    rw [inl_fW hb hf h0, multiTorus_apply_pairF hb hf hs.1, ← inl_fW hb hf h0,
      ← Units.val_inv_eq_inv_val] at h3
    exact congrArg Prod.fst h3
  · exact (e2 v).trans ((multiTorus_mem_hypTorus hb hf 0 t).1 _ hv)
  · exact (e2 _).trans (multiTorus_apply_pairE hb hf ht.1 _)
  · refine (e2 _).trans ((multiTorus_apply_pairF hb hf ht.1 _).trans ?_)
    rw [Units.val_inv_eq_inv_val]; rfl

/-- The anisotropic part of `W` is zero when the pairs exhaust the basis. -/
private theorem lt_of_orthFrame_ne_bot (h0 : ∀ h, b ⟨0, h⟩ = d.z00) (hb : IsOrthoBasis d.Q0 b)
    (h : orthFrame d.QW (eW hf) (fW hf) ≠ ⊥) : 1 + 2 * numPairs l 1 < n := by
  by_contra hn
  refine h ((Submodule.eq_bot_iff _).2 fun w hw => ?_)
  have hw' : ((w, 0) : d.V0) ∈ pairCompl b l 1 := by
    rw [(isHypFrame_pair hb hf 1).mem_iff]
    intro i
    rw [← inl_eW hb hf h0, ← inl_fW hb hf h0, polar_Q0_of_snd rfl, polar_Q0_of_snd rfl]
    exact hw i
  have hxc := (Basis.mem_span_image b).1
    (show ((w, 0) : d.V0) ∈ Submodule.span F _ from hw')
  suffices h1 : ((w, 0) : d.V0) = 0 from congrArg Prod.fst h1
  refine b.repr.injective (Finsupp.ext fun i => ?_)
  rw [map_zero, zero_apply]
  by_cases hi0 : i.val = 0
  · have hi' : i = ⟨0, i.pos⟩ := Fin.ext hi0
    have hp : polar d.Q0 (b i) (w, 0) = 0 := by
      rw [hi', h0, polar_comm, polar_Q0_of_snd rfl]
      simp [z00]
    rw [hb.repr_eq_polar_div, hp, zero_div]
  · by_contra hne
    have := hxc (Finsupp.mem_support_iff.mpr hne)
    have hi := i.2
    simp only [Set.mem_ofPred_eq] at this
    omega

private theorem lt_of_pairCompl_ne_bot (h : pairCompl b l 0 ≠ ⊥) : 2 * numPairs l 0 < n := by
  by_contra hn
  refine h (Submodule.span_eq_bot.2 ?_)
  rintro _ ⟨i, hi, rfl⟩
  have := i.2
  simp only [Set.mem_ofPred_eq] at hi
  omega

/-- **If `x = a g₀` lies in the cone, then `g₀⁻¹` lies in the closed positive chamber of `P̄₀`.** -/
theorem inChamber_of_mem_cone (h0 : ∀ h, b ⟨0, h⟩ = d.z00) (hx : x ∈ d.cone hb hf)
    (ha₁ : (d.Pbar a).1 = 1) (ha₂ : ((d.Pbar a).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ)
    (hxa : x = a * d.baseToG g₀) :
    ∃ hg : g₀⁻¹ ∈ (coneLevi hb hf h0).M, (coneLevi hb hf h0).InChamber ⟨g₀⁻¹, hg⟩ := by
  obtain ⟨s, t, hs, ht, h1, h2⟩ := exists_isDiag_of_mem_cone h0 hx ha₁ ha₂ hxa
  have hg : g₀⁻¹ ∈ (coneLevi hb hf h0).M := Subgroup.mem_inf.2
    ⟨Subgroup.mem_comap.2 (h1.mem_flagLevi (isHypFrame_coneW hb hf h0) _),
      Subgroup.mem_comap.2 (h2.mem_flagLevi (isHypFrame_coneV hb hf) _)⟩
  refine ⟨hg, ?_, ?_⟩
  · exact (isHypFrame_coneW hb hf h0).inFactorChamber_of_rel d.nondeg ⟨_, hg.1⟩ h1
      (rel_revCoord hs) fun h i => hs.2.2 (hs.1 ▸ lt_of_orthFrame_ne_bot h0 hb h) _
        (List.getElem_mem _)
  · exact (isHypFrame_coneV hb hf).inFactorChamber_of_rel d.base.nondeg_QV ⟨_, hg.2⟩ h2
      (rel_revCoord ht) fun h i => ht.2.2 (by
        rw [ht.1, zero_add]; exact lt_of_pairCompl_ne_bot h) _ (List.getElem_mem _)

end GGPData

end GSpinGGP
