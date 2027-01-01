/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.FrameAppend
import GSpinGGP.Foundations.ModularCharacterNormal
import GSpinGGP.GGP.FrameFlag
import GSpinGGP.GGP.LeviDiagConj
import GSpinGGP.GGP.LeviEmbeddingTopology
import GSpinGGP.GGP.TorusEmbed
import GSpinGGP.HarmonicAnalysis.XiConjugate
import GSpinGGP.TraceFormula.WeakCartan
import GSpinGGP.TraceFormula.XiDiagonal
import GSpinGGP.TraceFormula.XiLevi

/-!
# `Ξ` of the Levi subgroup of the stabilizer of `Z_•` and of `G₀ = GSpin(W) × GSpin(V₀)`

`G₀` is the group of the datum `d.base` (`r = 0`, `V₀ = W ⊕ ⟨z₀⟩`) and `M = GSpin(W) × M_V` the
Levi subgroup of `P = GSpin(W) × P_V`, with `P_V` the stabilizer of the flag `Z_•`; `G₀` is a normal
subgroup of `M` with `M / G₀` a split torus.

* `isHypFrame_zb`: `z_{-1}, …, z_{-r}` is a hyperbolic frame of `V` with complement `ι₀(V₀)`.
* `isHypFrame_joint`, `anisotropic_joint`: a maximal hyperbolic frame of `V₀` and the vectors
  `z_{±1}, …, z_{±r}` form a maximal frame of `V`.
* `baseToG`, `baseToM`: the embeddings `G₀ → G` and `G₀ → M`; `baseToG_diag`: compatible with
  the diagonal embeddings of `GSpin(W)`.
* `modularCharacter_flagLeviZ_baseToG`: `δ_P = 1` on `G₀`.
* `modularCharacter_flagLeviZ_torusZ`: `δ_P(a) = ∏_j |τ_j|^{m+1+2j}` on the torus acting on `Z_•`.
* `exists_xi_baseToM_le`: **`Ξ^M ≤ C Ξ^{G₀}` on `G₀`**, for the compatible minimal parabolic
  subgroups `jointP` and `baseP` of the two frames.

`exists_xi_baseToM_le` is non-archimedean because `IwasawaPair` is; the statement is the same over
`ℝ` and `ℂ`.  The rest is algebra and holds over the three fields.
-/

noncomputable section

open Module QuadraticMap MeasureTheory

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

open WeakCartan

/-! ## 1. A maximal frame of `V` from one of `V₀` -/

section JointFrame

variable {d} {n : ℕ} {W' : Submodule F d.V0} {e f : Fin n → d.V0}

/-- The isotropic vectors `ι₀(e₀), …, ι₀(e_{n-1}), z_{-1}, …, z_{-r}` of `V`. -/
def jointE (e : Fin n → d.V0) : Fin (n + d.r) → d.V :=
  Fin.append (d.iota0 ∘ e) (zb (d := d) ∘ Fin.rev)

/-- Their duals. -/
def jointF (f : Fin n → d.V0) : Fin (n + d.r) → d.V :=
  Fin.append (d.iota0 ∘ f) (zbD (d := d) ∘ Fin.rev)

theorem jointF_natAdd (e : Fin n → d.V0) (j : Fin d.r) :
    jointF e (Fin.natAdd n j) = (2 * (d.ν : F))⁻¹ • d.zV ((j : ℤ) + 1) := by
  rw [jointF, Fin.append_right, Function.comp_apply, zbD]
  congr 2
  have := j.isLt
  rw [Fin.val_rev]; omega

theorem jointE_natAdd (f : Fin n → d.V0) (j : Fin d.r) :
    jointE f (Fin.natAdd n j) = d.zV (-(j : ℤ) - 1) := by
  rw [jointE, Fin.append_right, Function.comp_apply, zb]
  congr 1
  have := j.isLt
  rw [Fin.val_rev]; omega

theorem jointF_castAdd (e : Fin n → d.V0) (i : Fin n) :
    jointF e (Fin.castAdd d.r i) = d.iota0 (e i) := by
  rw [jointF, Fin.append_left, Function.comp_apply]

theorem jointE_castAdd (f : Fin n → d.V0) (i : Fin n) :
    jointE f (Fin.castAdd d.r i) = d.iota0 (f i) := by
  rw [jointE, Fin.append_left, Function.comp_apply]

/-- `ι₀ : V₀ → V` as an isometry. -/
def iota0Isom : d.base.QV →qᵢ d.QV := ⟨d.iota0, d.QV_iota0⟩

/-- The frame `z_{-1}, …, z_{-r}` of `V`, with complement `ι₀(V₀)`. -/
theorem isHypFrame_zb : IsHypFrame d.QV (LinearMap.range d.iota0Isom.toLinearMap)
    (zb (d := d) ∘ Fin.rev) (zbD (d := d) ∘ Fin.rev) where
  polar_ee _ _ := polar_zb_zb _ _
  polar_ff _ _ := polar_zbD_zbD _ _
  polar_ef i j := by simp only [Function.comp_apply, polar_zb_zbD, Fin.rev_inj]
  mem_iff v := by
    constructor
    · rintro ⟨x, rfl⟩ i
      exact ⟨(polar_comm _ _ _).trans (polar_zb_iota0 (d := d) _ x),
        (polar_comm _ _ _).trans (polar_zbD_iota0 (d := d) _ x)⟩
    · refine fun hv => ⟨d.pi0 v, (d.eq_iota0_pi0 fun i hi => ?_).symm⟩
      have hν : (d.ν : F) ≠ 0 := d.ν.ne_zero
      have h2 : (2 : F) ≠ 0 := two_ne_zero
      rcases Nat.lt_or_gt_of_ne hi with hlt | hgt
      · have h := (hv (Fin.rev ⟨i, hlt⟩)).2
        rw [Function.comp_apply, Fin.rev_rev, zbD, polar_smul_right, polar_eq_two_mul_bform,
          bform_zV_eq _ _ (abs_pos_le _)] at h
        simp only [smul_eq_mul, mul_eq_zero, inv_eq_zero, h2, hν, false_or] at h
        convert h using 2
        exact Fin.ext (by simp)
      · have h := (hv (Fin.rev ⟨2 * d.r - i, by have := i.2; omega⟩)).1
        rw [Function.comp_apply, Fin.rev_rev, zb, polar_eq_two_mul_bform,
          bform_zV_eq _ _ (abs_neg_le _)] at h
        simp only [mul_eq_zero, h2, hν, false_or] at h
        convert h using 2
        exact Fin.ext (by have := i.2; simp only; omega)

/-- A frame of `V₀` and the vectors `z_{±1}, …, z_{±r}` form a frame of `V`. -/
theorem isHypFrame_joint (hF : IsHypFrame d.Q0 W' e f) :
    IsHypFrame d.QV (W'.map d.iota0Isom.toLinearMap) (jointE e) (jointF f) :=
  isHypFrame_zb.append_map d.iota0Isom hF

/-- The joint frame is maximal when that of `V₀` is. -/
theorem anisotropic_joint (hW' : (d.Q0.restrict W').Anisotropic) :
    (d.QV.restrict (W'.map d.iota0Isom.toLinearMap)).Anisotropic :=
  IsHypFrame.anisotropic_restrict_map d.iota0Isom hW'

end JointFrame

/-! ## 2. The embedding `G₀ → G` -/

/-- `GSpin(V₀) → GSpin(V)`. -/
def inclV0 : GSpin d.base.QV →* GSpin d.QV := GSpin.map d.iota0Isom d.base.nondeg_QV

/-- `GSpin(V₀)` acts on `V = V₀ ⊕ ⟨z_{±1}, …, z_{±r}⟩` through `V₀`. -/
theorem specP_inclV0 (y : GSpin d.base.QV) :
    specP d.QV (d.inclV0 y) = d.extV0 (specP d.base.QV y) := by
  refine LinearEquiv.ext fun v => ?_
  have hu : d.pi0 (v - d.iota0 (d.pi0 v)) = 0 := by rw [map_sub, pi0_iota0, sub_self]
  have h1 : specP d.QV (d.inclV0 y) (v - d.iota0 (d.pi0 v)) = v - d.iota0 (d.pi0 v) :=
    specP_map_apply_of_orth d.iota0Isom d.base.nondeg_QV y fun w =>
      d.polar_iota0_of_pi0_eq_zero w hu
  have h2 : specP d.QV (d.inclV0 y) (d.iota0 (d.pi0 v)) =
      d.iota0 (specP d.base.QV y (d.pi0 v)) :=
    specP_map_apply d.iota0Isom d.base.nondeg_QV y (d.pi0 v)
  rw [map_sub, h2, sub_eq_iff_eq_add] at h1
  rw [h1, extV0_apply, map_sub]
  abel

/-- `G₀ = GSpin(W) × GSpin(V₀) → G`. -/
def baseToG : ↥d.base.G →* ↥d.G := d.pair.comp (d.base.fst.prod (d.inclV0.comp d.base.snd))

theorem baseToG_diag (a : GSpin d.QW) : d.baseToG (d.base.diag a) = d.diag a := by
  refine d.G_ext rfl ?_
  change d.inclV0 (d.base.incl a) = d.incl a
  have h : d.iota0Isom.comp (QuadraticMap.Isometry.inl d.base.QW d.base.QZ) =
      QuadraticMap.Isometry.inl d.QW d.QZ := by
    refine QuadraticMap.Isometry.ext fun v => ?_
    change d.iota0 (v, 0) = (v, 0)
    exact Prod.ext rfl (zero_smul F _)
  change GSpin.map _ _ (GSpin.map _ _ a) = GSpin.map _ _ a
  rw [← GSpin.map_comp _ _ d.base.nondeg d.base.nondeg_QV]
  congr 1
  rw [h]

theorem isClosedEmbedding_baseToG : Topology.IsClosedEmbedding d.baseToG :=
  d.pairEquiv.toHomeomorph.isClosedEmbedding.comp
    ((Topology.IsClosedEmbedding.id.prodMap
      (GSpin.isClosedEmbedding_map d.iota0Isom d.base.nondeg_QV)).comp
      d.base.pairEquiv.symm.toHomeomorph.isClosedEmbedding)

/-! ## 3. The Levi subgroup of the stabilizer of `Z_•` -/

/-- The Levi datum of the stabilizer `P = GSpin(W) × P_V` of `Z_•`. -/
def flagLeviZ : d.FlagLeviDatum where
  FW := (IsWtGrading.zero d.QW (Pi.basisFun F (Fin d.m))).flag d.nondeg
  FV := d.flag
  ιW := Fin d.m
  ιV := Fin d.m ⊕ Fin (2 * d.r + 1)
  bW := Pi.basisFun F (Fin d.m)
  wtW := 0
  bV := d.stdBasis
  wtV := d.stdWt
  hsW := (IsWtGrading.zero d.QW _).isFlagSplitting_flag d.nondeg
  hsV := d.isFlagSplitting_stdBasis

theorem mem_flagLeviZ_W (w : GSpin d.QW) :
    w ∈ flagLevi (Q := d.QW) d.flagLeviZ.bW d.flagLeviZ.wtW :=
  mem_flagLevi_iff.2 fun _ _ hi => absurd rfl hi

theorem inclV0_mem_flagLevi (y : GSpin d.base.QV) :
    d.inclV0 y ∈ flagLevi (Q := d.QV) d.stdBasis d.stdWt := by
  refine GSpin.map_mem_flagLevi _ _ _ _ d.isFlagSplitting_stdBasis.orth ?_ y
  ext v
  rw [← isHomog_iff_mem_wtSpan, d.isHomog_zero_iff]
  constructor
  · exact fun h => ⟨d.pi0 v, (d.eq_iota0_pi0 h).symm⟩
  · rintro ⟨x, rfl⟩ i hi
    change (d.iota0 x).2 i = 0
    simp [iota0_apply, zvec, show ¬ ((i : ℤ) - d.r = 0) by omega]

theorem baseToG_mem (g : ↥d.base.G) : d.baseToG g ∈ d.flagLeviZ.M :=
  Subgroup.mem_inf.2 ⟨Subgroup.mem_comap.2 (d.mem_flagLeviZ_W _),
    Subgroup.mem_comap.2 (d.inclV0_mem_flagLevi _)⟩

/-- `G₀ → M`. -/
def baseToM : ↥d.base.G →* ↥d.flagLeviZ.M := d.baseToG.codRestrict _ d.baseToG_mem

/-- The modular character of `P` is trivial on `G₀`. -/
theorem modularCharacter_flagLeviZ_baseToG (g : ↥d.base.G) :
    Measure.modularCharacter
      (⟨d.baseToG g, d.flagLeviZ.isLevi.le (d.baseToG_mem g)⟩ : ↥d.flagLeviZ.P) = 1 := by
  refine d.flagLeviZ.modularCharacter_flagStab_eq_one_of_wt_ne_zero (d.baseToM g)
    (fun i hi => absurd rfl hi) fun i hi => ?_
  change specP d.QV (d.inclV0 (d.base.snd g)) (d.stdBasis i) = d.stdBasis i
  rw [specP_inclV0]
  rcases i with j | i
  · exact absurd rfl hi
  · refine d.extV0_apply_of_fixed ?_
    have h : d.pi0 (d.zV ((i : ℤ) - d.r)) = 0 := d.pi0_zV hi
    rw [stdBasis_inr, h, map_zero]

/-- `M` acts on `V₀`: `m ι₀(V₀) = ι₀(V₀)`, and `m = a(τ) (m₀ ⊕ 1)` there with `m₀ ∈ SO(V₀)`. -/
theorem exists_specP_snd_of_mem_flagLeviZ {m : ↥d.G} (hm : m ∈ d.flagLeviZ.M) :
    ∃ (τ : Fin d.r → Fˣ) (y : GSpin d.base.QV),
      specP d.QV (d.snd m) = d.torusZ τ * specP d.QV (d.inclV0 y) := by
  obtain ⟨τ, m₀, hm₀, h⟩ := d.exists_torusZ_extV0_of_isHomog (mem_flagLevi_iff.1 hm.2)
  obtain ⟨y, hy⟩ := gspin_specP_surjective_SO d.base.QV d.base.nondeg_QV m₀ hm₀.1 hm₀.2
  exact ⟨τ, y, by rw [h, specP_inclV0, hy]⟩

/-- `G₀` is normal in `M`. -/
theorem exists_conj_baseToG {m : ↥d.G} (hm : m ∈ d.flagLeviZ.M) (g : ↥d.base.G) :
    ∃ g', m * d.baseToG g * m⁻¹ = d.baseToG g' := by
  obtain ⟨τ, y, h⟩ := d.exists_specP_snd_of_mem_flagLeviZ hm
  obtain ⟨y', hy'⟩ := GSpin.exists_conj_map_eq d.nondeg_QV d.iota0Isom d.base.nondeg_QV
    (g := d.snd m) (fun w => ⟨specP d.base.QV y w, by
      change specP d.QV (d.snd m) (d.iota0 w) = d.iota0 _
      rw [h, specP_inclV0, mul_apply_eq_comp, extV0_iota0, torusZ_iota0]⟩) (d.base.snd g)
  exact ⟨d.base.pair (d.fst m * d.base.fst g * (d.fst m)⁻¹, y'), d.G_ext rfl hy'⟩

section Parabolic

variable {d} {n : ℕ} {W' : Submodule F d.V0} {e f : Fin n → d.V0}
  (hF : IsHypFrame d.Q0 W' e f) (FW : IsotropicFlag d.QW)

/-- The minimal parabolic subgroup of `G₀` of a flag of `W` and a maximal frame of `V₀`. -/
abbrev baseP : Subgroup ↥d.base.G :=
  d.base.whittB FW (IsHypFrame.flag (Q := d.base.QV) hF d.base.nondeg_QV)

/-- The minimal parabolic subgroup of `G` of a flag of `W` and the joint frame of `V`. -/
abbrev jointP : Subgroup ↥d.G := d.whittB FW ((isHypFrame_joint hF).flag d.nondeg_QV)

/-- The minimal parabolic subgroup of `G` meets `G₀` in that of `G₀`. -/
theorem baseToG_mem_jointP_iff (g : ↥d.base.G) : d.baseToG g ∈ jointP hF FW ↔ g ∈ baseP hF FW := by
  refine and_congr Iff.rfl ?_
  change d.inclV0 (d.base.snd g) ∈ flagStab _ ↔ d.base.snd g ∈ flagStab _
  rw [IsHypFrame.mem_flagStab_flag_iff, IsHypFrame.mem_flagStab_flag_iff, specP_inclV0]
  set A := specP d.base.QV (d.base.snd g)
  constructor
  · intro h i
    have h1 := h (Fin.castAdd _ i)
    simp only [jointE, Fin.append_left, Function.comp_apply, extV0_iota0] at h1
    have h2 := Submodule.mem_map_of_mem (f := d.pi0) h1
    rw [d.pi0_iota0, Submodule.map_span] at h2
    refine Submodule.span_le.2 ?_ h2
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    induction l using Fin.addCases with
    | left l =>
      rw [Fin.append_left, Function.comp_apply, d.pi0_iota0]
      exact Submodule.subset_span ⟨l, hl, rfl⟩
    | right l =>
      rw [Fin.append_right, Function.comp_apply, zb, d.pi0_zV (by have := l.rev.2; omega)]
      exact zero_mem _
  · intro h i
    induction i using Fin.addCases with
    | left i =>
      simp only [jointE, Fin.append_left, Function.comp_apply, extV0_iota0]
      have h2 := Submodule.mem_map_of_mem (f := d.iota0) (h i)
      rw [Submodule.map_span] at h2
      refine Submodule.span_mono ?_ h2
      rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
      exact ⟨Fin.castAdd _ l, hl, by rw [Fin.append_left]; rfl⟩
    | right i =>
      have h3 : d.extV0 A (jointE e (Fin.natAdd n i)) = jointE e (Fin.natAdd n i) := by
        rw [jointE, Fin.append_right]
        refine d.extV0_apply_of_fixed ?_
        rw [Function.comp_apply, zb, d.pi0_zV (by have := i.rev.2; omega), map_zero]
      rw [h3]
      exact Submodule.subset_span ⟨_, le_refl (Fin.natAdd n i), rfl⟩

/-- The torus `A` preserves the lines of the joint frame. -/
theorem torusZ_jointE (τ : Fin d.r → Fˣ) (e : Fin n → d.V0) (i : Fin (n + d.r)) :
    ∃ c : F, d.torusZ τ (jointE e i) = c • jointE e i := by
  induction i using Fin.addCases with
  | left i => exact ⟨1, by rw [jointE, Fin.append_left, one_smul]; exact d.torusZ_iota0 τ _⟩
  | right i =>
    refine ⟨d.torusCoeff τ ⟨(-((d.r : ℤ) - (i.rev : ℕ)) + d.r).toNat, ?_⟩, ?_⟩
    · have := i.rev.2; omega
    · rw [jointE, Fin.append_right]
      exact d.torusZ_zV τ (abs_neg_le _)

/-- `M = (P₀ ∩ M) G₀`. -/
theorem exists_mul_baseToG {m : ↥d.G} (hm : m ∈ d.flagLeviZ.M) :
    ∃ p ∈ jointP hF FW, ∃ g, m = p * d.baseToG g := by
  obtain ⟨τ, y, h⟩ := d.exists_specP_snd_of_mem_flagLeviZ hm
  refine ⟨d.pair (1, d.snd m * (d.inclV0 y)⁻¹), ⟨one_mem (flagStab FW), ?_⟩,
    d.base.pair (d.fst m, y), d.G_ext (one_mul _).symm (inv_mul_cancel_right _ _).symm⟩
  change d.snd m * (d.inclV0 y)⁻¹ ∈ flagStab _
  rw [IsHypFrame.mem_flagStab_flag_iff, map_mul, map_inv, h, mul_inv_cancel_right]
  intro i
  obtain ⟨c, hc⟩ := torusZ_jointE τ e i
  rw [hc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, le_refl i, rfl⟩)

/-- The minimal parabolic subgroup of the joint frame lies in the stabilizer opposite to that
of `Z_•`: the joint flag begins with `⟨z_{-r}⟩ ⊂ ⋯ ⊂ ⟨z_{-r}, …, z_{-1}⟩`. -/
theorem jointP_le : jointP hF FW ≤ d.flagLeviZ.opp.P := by
  refine inf_le_inf (Subgroup.comap_mono ?_) (Subgroup.comap_mono fun g hg => ?_)
  · exact le_of_le_of_eq le_top (flagStab_eq_top_of_len_eq_zero _ rfl).symm
  rw [IsHypFrame.mem_flagStab_flag_iff] at hg
  refine mem_flagStab_iff.2 fun i v hv => ?_
  have hsub : (d.isFlagSplitting_stdBasis.oppFlag d.nondeg_QV).sub i =
      Submodule.span F (d.stdBasis '' {j | (d.r : ℤ) + 1 - (i : ℕ) ≤ -d.stdWt j}) :=
    d.isFlagSplitting_stdBasis.oppFlag_sub d.nondeg_QV i
  have hi : (i : ℕ) ≤ d.r := Nat.lt_succ_iff.1 i.2
  -- the vectors `z_{-k}`, `k ≥ r + 1 - i`, span the `i`-th step
  have hz : ∀ l : Fin d.r, (d.r : ℤ) - i ≤ l →
      jointE e (Fin.natAdd n l) ∈ (d.isFlagSplitting_stdBasis.oppFlag d.nondeg_QV).sub i := by
    intro l hl
    rw [hsub]
    refine Submodule.subset_span ⟨Sum.inr ⟨l.rev, by have := l.rev.2; omega⟩, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, stdWt, Sum.elim_inr, Fin.val_rev]
      have := l.2; omega
    · rw [stdBasis_inr, jointE, Fin.append_right, Function.comp_apply, zb]
      congr 1; simp
  change v ∈ (d.isFlagSplitting_stdBasis.oppFlag d.nondeg_QV).sub i at hv
  change specP d.QV g v ∈ (d.isFlagSplitting_stdBasis.oppFlag d.nondeg_QV).sub i
  rw [hsub] at hv
  refine Submodule.span_induction (p := fun v _ => specP d.QV g v ∈
    (d.isFlagSplitting_stdBasis.oppFlag d.nondeg_QV).sub i) ?_ (by rw [map_zero]; exact zero_mem _)
    (fun x y _ _ hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun c x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ _ hx) hv
  rintro _ ⟨j | k, hj, rfl⟩
  · simp only [Set.mem_ofPred_eq, stdWt, Sum.elim_inl] at hj
    omega
  · simp only [Set.mem_ofPred_eq, stdWt, Sum.elim_inr] at hj
    have hk : (k : ℕ) < d.r := by omega
    have hzk : d.stdBasis (Sum.inr k) = jointE e (Fin.natAdd n (⟨k, hk⟩ : Fin d.r).rev) := by
      rw [stdBasis_inr, jointE, Fin.append_right, Function.comp_apply, Fin.rev_rev, zb]
      congr 1; simp
    rw [hzk]
    refine Submodule.span_le.2 ?_ (hg _)
    rintro _ ⟨l, hl, rfl⟩
    have hl' : n + (d.r - (k + 1)) ≤ (l : ℕ) := by
      have := Fin.le_def.1 (Set.mem_ofPred_eq ▸ hl)
      simpa [Fin.val_rev] using this
    induction l using Fin.addCases with
    | left l => have := l.2; simp only [Fin.val_castAdd] at hl'; omega
    | right l => refine hz l ?_; simp only [Fin.val_natAdd] at hl'; omega

end Parabolic

/-- **The modular character of `P₀ ∩ M` restricts to that of `P₀ ∩ G₀`**, `G₀` being normal
in `M`. -/
theorem modularCharacter_baseToM {Pb : Subgroup ↥d.base.G} {PM : Subgroup ↥d.flagLeviZ.M}
    (hPb : IsClosed (Pb : Set ↥d.base.G)) (hPM : IsClosed (PM : Set ↥d.flagLeviZ.M))
    [LocallyCompactSpace ↥Pb] [LocallyCompactSpace ↥PM]
    (h : ∀ g, d.baseToM g ∈ PM ↔ g ∈ Pb) (p : ↥Pb) :
    Measure.modularCharacter (⟨d.baseToM p, (h p).2 p.2⟩ : ↥PM) = Measure.modularCharacter p := by
  let φ : ↥Pb →* ↥PM := (d.baseToM.comp Pb.subtype).codRestrict PM fun q => (h q).2 q.2
  have hφ : Topology.IsClosedEmbedding φ :=
    (d.flagLeviZ.isLevi.isClosed.isClosedEmbedding_subtypeVal.comp
      hPM.isClosedEmbedding_subtypeVal).of_comp_iff.1
        (d.isClosedEmbedding_baseToG.comp hPb.isClosedEmbedding_subtypeVal)
  have : φ.range.Normal := ⟨by
    rintro _ ⟨q, rfl⟩ x
    obtain ⟨g', hg'⟩ := d.exists_conj_baseToG x.1.2 q
    have h1 : (x : ↥d.flagLeviZ.M) * d.baseToM q * (x : ↥d.flagLeviZ.M)⁻¹ = d.baseToM g' :=
      Subtype.ext hg'
    refine ⟨⟨g', (h g').1 (h1 ▸ PM.mul_mem (PM.mul_mem x.2 ((h q).2 q.2)) (PM.inv_mem x.2))⟩, ?_⟩
    exact Subtype.ext h1.symm⟩
  have H : TopologicalGroup.IsSES φ (QuotientGroup.mk' φ.range) :=
    { isClosedEmbedding := hφ
      isOpenQuotientMap :=
        (TopologicalGroup.IsSES.ofClosedSubgroup φ.range hφ.isClosed_range).isOpenQuotientMap
      mulExact := fun x => (QuotientGroup.eq_one_iff x) }
  exact H.modularCharacter_map p

/-- Instance search does not see through `d.base`. -/
instance locallyCompactSpace_base_G : LocallyCompactSpace ↥d.base.G :=
  GGPData.instLocallyCompactSpaceG d.base

/-- **`Ξ^M ≪ Ξ^{G₀}` on `G₀`**, `M` the Levi subgroup of the stabilizer of `Z_•`: `M` is `G₀` times
elements of `P₀` that centralize `G₀` up to scalars, so `M = (P₀ ∩ M) K₀` with `K₀ ⊆ G₀`, and
`δ_{P₀ ∩ M} = δ_{P₀ ∩ G₀}` on `P₀ ∩ G₀` (Thesis, proof of Lemma 8.2.1(ii); BP, proof of Lemma
6.5.1(ii)). -/
theorem exists_xi_baseToM_le {n : ℕ} {W' : Submodule F d.V0} {e f : Fin n → d.V0}
    (hF : IsHypFrame d.Q0 W' e f) (FW : IsotropicFlag d.QW) (IM : IwasawaPair ↥d.flagLeviZ.M)
    (hIM : IM.P = (jointP hF FW).subgroupOf d.flagLeviZ.M) (I : IwasawaDecomp ↥d.base.G)
    (hI : I.P = baseP hF FW) :
    ∃ C : ℝ, 0 < C ∧ ∀ g, IM.xi (d.baseToM g) ≤ C * I.xi g := by
  have hmem : ∀ g, d.baseToM g ∈ IM.P ↔ g ∈ I.P := fun g => by
    rw [hIM, hI]; exact baseToG_mem_jointP_iff hF FW g
  have hcont : Continuous d.baseToM := d.isClosedEmbedding_baseToG.continuous.subtype_mk _
  let J : IwasawaDecomp ↥d.flagLeviZ.M :=
    { P := IM.P
      K := I.K.map d.baseToM
      isClosed_P := IM.isClosed_P
      isCompact_K := I.isCompact_K.image hcont
      mul_eq := fun m => by
        obtain ⟨p, hp, g, h⟩ := exists_mul_baseToG hF FW m.2
        obtain ⟨q, hq, k, hk, rfl⟩ := I.mul_eq g
        have hpM : p ∈ d.flagLeviZ.M := by
          rw [← mul_inv_eq_iff_eq_mul] at h
          rw [← h]; exact mul_mem m.2 (inv_mem (d.baseToG_mem _))
        refine ⟨⟨p, hpM⟩ * d.baseToM q, IM.P.mul_mem (by rw [hIM]; exact hp) ((hmem q).2 hq),
          d.baseToM k, ⟨k, hk, rfl⟩, Subtype.ext ?_⟩
        rw [h, map_mul, ← mul_assoc]; rfl }
  have hP : ∀ p : ↥I.P, d.baseToM p ∈ J.P := fun p => (hmem p).2 p.2
  have : SecondCountableTopology ↥d.flagLeviZ.M :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨_, C, _, hC, h⟩ := IM.toIwasawaDecomp.exists_xi_equiv J rfl
  refine ⟨C, hC, fun g => (h _).2.trans_eq (congrArg (C * ·) ?_)⟩
  exact I.xi_map J d.baseToM hcont hP (fun p => congrArg NNReal.toReal
    (d.modularCharacter_baseToM I.isClosed_P IM.isClosed_P hmem p)) rfl g

end GGPData

/-! ## The modular character of `P` on the split torus of `M` -/

namespace GGPData

open WeakCartan MeasureTheory.Measure

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F] (d : GGPData F)

/-- The exponents of the modular character of `P`: `dim W + 1 + 2 j` at `z_{j+1}`. -/
private theorem wtModExp_stdWt (j : Fin d.r) :
    wtModExp d.stdWt ((j : ℤ) + 1) = d.m + 1 + 2 * (j : ℕ) := by
  have hj := j.isLt
  have key : ∀ (p : ℤ → Prop) [DecidablePred p], Fintype.card {i // p (d.stdWt i)} =
      (if p 0 then d.m else 0) +
        (Finset.univ.filter fun i : Fin (2 * d.r + 1) => p ((i : ℤ) - d.r)).card := fun p _ => by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type, Finset.card_filter]
    refine congrArg₂ (· + ·) ?_ rfl
    by_cases h : p 0
    · exact (Finset.sum_congr rfl fun i _ => ite_eq_left h).trans (by simp [h])
    · exact (Finset.sum_congr rfl fun i _ => ite_eq_right h).trans (by simp [h])
  have h1 : (Finset.univ.filter fun i : Fin (2 * d.r + 1) => (i : ℤ) - d.r = 0) =
      {⟨d.r, by omega⟩} := by
    ext i; simp only [Finset.mem_filter_univ, Finset.mem_singleton, Fin.ext_iff]; omega
  have h2 : (Finset.univ.filter fun i : Fin (2 * d.r + 1) => (i : ℤ) - d.r = (j : ℤ) + 1) =
      {⟨d.r + j + 1, by omega⟩} := by
    ext i; simp only [Finset.mem_filter_univ, Finset.mem_singleton, Fin.ext_iff]; omega
  have h3 : (Finset.univ.filter fun i : Fin (2 * d.r + 1) =>
      0 < (i : ℤ) - d.r ∧ (i : ℤ) - d.r < (j : ℤ) + 1) =
      Finset.Ioo ⟨d.r, by omega⟩ ⟨d.r + j + 1, by omega⟩ := by
    ext i; simp only [Finset.mem_filter_univ, Finset.mem_Ioo, Fin.lt_def]; omega
  rw [wtModExp, key (· = 0), key (· = (j : ℤ) + 1), key fun x => 0 < x ∧ x < (j : ℤ) + 1,
    h1, h2, h3]
  simp only [Finset.card_singleton, Fin.card_Ioo, ite_true, lt_irrefl, false_and, ite_false]
  rw [ite_eq_right (by omega)]
  omega

/-- **`δ_P(a) = ∏_j |τ_j|^{m+1+2j}`** for `a ∈ A(F)` acting on `Ṽ` by `a(τ)`, where `P` is the
stabilizer of `Z_•`. -/
theorem modularCharacter_flagLeviZ_torusZ {a : ↥d.G} (ha : a ∈ d.flagLeviZ.M) {τ : Fin d.r → Fˣ}
    (ha₂ : ((d.Pbar a).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ) :
    (modularCharacter (⟨a, d.flagLeviZ.isLevi.le ha⟩ : ↥d.flagLeviZ.P) : ℝ) =
      ∏ j : Fin d.r, absF (τ j : F) ^ (d.m + 1 + 2 * (j : ℕ)) := by
  rw [d.flagLeviZ.modularCharacter_flagStab_eq_prod_wtDet ⟨a, ha⟩]
  have : IsEmpty (Fin d.flagLeviZ.FW.len) := inferInstanceAs (IsEmpty (Fin 0))
  rw [Fintype.prod_empty, one_mul]
  refine Finset.prod_congr rfl fun (j : Fin d.r) _ => congrArg₂ (fun x k => absF x ^ k) ?_
    (d.wtModExp_stdWt j)
  rw [wtDet_apply]
  refine (det_wtBlock_of_diag (b := d.stdBasis) (wt := d.stdWt)
    (s := Sum.elim (fun _ => 1) fun i => (d.torusCoeff τ i : F)) (fun i => ?_) _).trans ?_
  · change specP d.QV (d.snd a) _ = _
    rw [show specP d.QV (d.snd a) = d.torusZ τ from ha₂]
    rcases i with i | i
    · rw [stdBasis_inl, torusZ_apply]
      rw [Sum.elim_inl, one_smul]
      exact Prod.ext rfl (funext fun _ => mul_zero _)
    · rw [stdBasis_inr]; exact d.torusZ_zV_fin τ i
  · have hj := j.isLt
    rw [Fintype.prod_sum_type,
      Finset.prod_eq_one (fun i _ => ite_eq_right (by simp [stdWt]; omega)),
      one_mul, Finset.prod_eq_single ⟨d.r + j + 1, by omega⟩ (fun i _ hi => ite_eq_right fun h => hi
        (Fin.ext (by simp only [stdWt, Sum.elim_inr] at h; simp only; omega))) (by simp),
      ite_eq_left (by simp [stdWt]; omega), Sum.elim_inr, torusCoeff_pos]

end GGPData

end GSpinGGP
