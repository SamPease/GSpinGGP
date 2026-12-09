/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.GSpin
import GSpinGGP.Literature.GSpin

/-!
# Contracting cocharacters of flag stabilizers

For an isotropic flag `Z₁ ⊂ ⋯ ⊂ Z_k` of a nondegenerate quadratic space `V`, with weight filtration
`V_{≥w}` (`flagWt`, Thesis §5.2), this file constructs:

1. **A splitting** of the filtration (`exists_flagSplitting`): a basis `bᵢ` of `V` with weights
   `wtᵢ` such that `V_{≥w}` is spanned by the `bᵢ` with `wtᵢ ≥ w`, and `b(bᵢ, bⱼ) = 0` unless
   `wtᵢ + wtⱼ = 0` (a hyperbolic basis `e, f` dual on `Z_k`, plus a basis of `(Z_k ⊕ Z_k')ᗮ`).
2. **The cocharacter** `λ(τ) : bᵢ ↦ τ^{wtᵢ} bᵢ` of `SO(V)` (`cochar`) and a lift `T ∈ GSpin(V)`
   (`exists_cochar_lift`, from the surjectivity of `GSpin → SO`).
3. **A Levi decomposition** (`exists_levi_decomp`; Thesis §5.1.2: `P = M ⋉ N`): every `p ∈ P_F` is
   `m y`, where `P(m)` is the graded part `gr P(p)` of `P(p)` (`grEnd`: the block-diagonal part in
   the basis `bᵢ`; an isometry of determinant `1`, as `gr P(p)⁻¹ P(p)` is unipotent) and
   `y ∈ K^× · N_F` (`P(y)` is trivial on the graded pieces).  Since `P(m)` commutes with `λ(τ)`,
   `m` commutes with `T` up to a central scalar
   (`exists_mul_eq_scalarGSpin_mul_of_isHomog`).

The contraction of `P_F` by `T` is in `GGP/Contraction.lean`.
-/

noncomputable section

open CliffordAlgebra Module Filter Topology

namespace GSpinGGP

/-! ## 1. A splitting of the weight filtration of a flag -/

section AdaptedBasis

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **An adapted basis compatible with a semisimple endomorphism**: for a finite filtration `Vf`
stable under a semisimple injective `A`, there is an adapted basis (as in `exists_adapted_basis`)
such that the span `S_w` of the basis vectors of each weight `w` satisfies `A v ∈ S_w ↔ v ∈ S_w`.
`S_w` is an `A`-stable complement of `Vf (w + 1)` in `Vf w`: take such complements
(`Module.End.isSemisimple_iff`) and replace each vector of an adapted basis by its component in
the complement of its weight. -/
theorem exists_adapted_basis_of_isSemisimple {Vf : ℤ → Submodule K V} (hanti : Antitone Vf)
    (N : ℕ) (htop : Vf (-N) = ⊤) (hbot : Vf N = ⊥) {A : V →ₗ[K] V}
    (hA : Module.End.IsSemisimple A)
    (hinj : Function.Injective A) (hAVf : ∀ w, ∀ v ∈ Vf w, A v ∈ Vf w) :
    ∃ (s : Set V) (b : Basis s K V) (wt : s → ℤ), (∀ i, b i ∈ Vf (wt i)) ∧
      (∀ i a, wt i < a → ∀ v ∈ Vf a, b.coord i v = 0) ∧
      ∀ w v, A v ∈ Submodule.span K (b '' {i | wt i = w}) ↔
        v ∈ Submodule.span K (b '' {i | wt i = w}) := by
  classical
  obtain ⟨s, e, wt, he, hcoord⟩ := exists_adapted_basis hanti N htop hbot
  have : Fintype s := FiniteDimensional.fintypeBasisIndex e
  -- `A`-stable complements `X w` of `Vf (w + 1)` in `Vf w`
  have hcompl : ∀ w, ∃ X : Submodule K V, (∀ v ∈ X, A v ∈ X) ∧ X ⊓ Vf (w + 1) = ⊥ ∧
      X ⊔ Vf (w + 1) = Vf w := by
    intro w
    obtain ⟨q, hq, hqc⟩ := Module.End.isSemisimple_iff.1 hA (Vf (w + 1))
      ((Module.End.mem_invtSubmodule A).2 fun v hv => hAVf _ v hv)
    have hle : Vf (w + 1) ≤ Vf w := hanti (by omega)
    refine ⟨q ⊓ Vf w, fun v hv => ⟨(Module.End.mem_invtSubmodule A).1 hq hv.1, hAVf w v hv.2⟩,
      eq_bot_iff.2 fun v hv => ?_, le_antisymm (sup_le inf_le_right hle) fun v hv => ?_⟩
    · exact (Submodule.disjoint_def.1 hqc.disjoint) v hv.2 hv.1.1
    · obtain ⟨a, c, ha, hc, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 hqc.codisjoint v
      have hcw : c ∈ Vf w := by
        have := sub_mem hv (hle ha)
        rwa [add_sub_cancel_left] at this
      exact add_mem (Submodule.mem_sup_right ha) (Submodule.mem_sup_left ⟨hc, hcw⟩)
  choose X hXA hXinf hXsup using hcompl
  have hXle : ∀ w, X w ≤ Vf w := fun w => (hXsup w).symm ▸ le_sup_left
  -- the components `y i ∈ X (wt i)` of the `e i`
  have hdec : ∀ i, ∃ y ∈ X (wt i), e i - y ∈ Vf (wt i + 1) := fun i => by
    have : e i ∈ X (wt i) ⊔ Vf (wt i + 1) := (hXsup _).symm ▸ he i
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 this
    exact ⟨y, hy, by rw [← hyz, add_sub_cancel_left]; exact hz⟩
  choose y hyX hyr using hdec
  -- `Vf a` is spanned by the `y i` of weight `≥ a`
  have hspan_e : ∀ a, Vf a ≤ Submodule.span K (e '' {i | a ≤ wt i}) := fun a v hv =>
    e.mem_span_image.2 fun i hi => by
      by_contra h
      refine Finsupp.mem_support_iff.1 hi ?_
      rw [← Basis.coord_apply]
      exact hcoord i a (by simpa using h) v hv
  have hspan : ∀ a, Vf a ≤ Submodule.span K (y '' {i | a ≤ wt i}) := by
    have key : ∀ n : ℕ, ∀ a : ℤ, (N : ℤ) - n ≤ a →
        Vf a ≤ Submodule.span K (y '' {i | a ≤ wt i}) := by
      intro n
      induction n with
      | zero =>
        intro a ha
        have : Vf a = ⊥ := eq_bot_iff.2 (hbot ▸ hanti (by push_cast at ha; omega))
        rw [this]
        exact bot_le
      | succ n ih =>
        intro a ha
        by_cases han : (N : ℤ) - n ≤ a
        · exact ih a han
        refine (hspan_e a).trans (Submodule.span_le.2 ?_)
        rintro _ ⟨i, hi, rfl⟩
        have hi : a ≤ wt i := hi
        have h1 : y i ∈ Submodule.span K (y '' {i | a ≤ wt i}) :=
          Submodule.subset_span ⟨i, hi, rfl⟩
        have h2 : e i - y i ∈ Submodule.span K (y '' {i | a ≤ wt i}) :=
          Submodule.span_mono (Set.image_mono (show {j | a + 1 ≤ wt j} ⊆ {j | a ≤ wt j} from
              fun j (hj : a + 1 ≤ wt j) => (by omega : a ≤ wt j)))
            (ih (a + 1) (by push_cast at ha ⊢; omega) (hanti (by omega) (hyr i)))
        simpa using add_mem h2 h1
    intro a
    by_cases ha : (-N : ℤ) ≤ a
    · exact key (2 * N) a (by push_cast; omega)
    · intro v hv
      have := key (2 * N) (-N) (by push_cast; omega) (show v ∈ Vf (-N) by rw [htop]; trivial)
      exact Submodule.span_mono (Set.image_mono (show {j | (-N : ℤ) ≤ wt j} ⊆ {j | a ≤ wt j} from
        fun j (hj : (-N : ℤ) ≤ wt j) => (by omega : a ≤ wt j))) this
  have htop' : ⊤ ≤ Submodule.span K (Set.range y) := fun v _ =>
    Submodule.span_mono (Set.image_subset_range _ _)
      (hspan (-N) (show v ∈ Vf (-N) by rw [htop]; trivial))
  let b := basisOfTopLeSpanOfCardEqFinrank y htop' (finrank_eq_card_basis e).symm
  have hb : ∀ i, b i = y i := fun i => by
    simp [b, coe_basisOfTopLeSpanOfCardEqFinrank]
  have hbimg : ∀ S : Set s, b '' S = y '' S := fun S => Set.image_congr fun i _ => hb i
  -- the weight spans are the complements
  have hSle : ∀ w, Submodule.span K (b '' {i | wt i = w}) ≤ X w := fun w =>
    Submodule.span_le.2 (by
      rintro _ ⟨i, hi, rfl⟩
      rw [hb]
      exact (show wt i = w from hi) ▸ hyX i)
  have hSX : ∀ w, Submodule.span K (b '' {i | wt i = w}) = X w := by
    intro w
    refine le_antisymm (hSle w) fun v hv => ?_
    have hv' := hspan w (hXle w hv)
    rw [← hbimg, show {i | w ≤ wt i} = {i | wt i = w} ∪ {i | w + 1 ≤ wt i} by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega, Set.image_union,
      Submodule.span_union] at hv'
    obtain ⟨u, hu, r, hr, rfl⟩ := Submodule.mem_sup.1 hv'
    have hr' : r ∈ Vf (w + 1) := Submodule.span_le.2 (by
      rintro _ ⟨i, hi, rfl⟩
      rw [hb]
      exact hanti (show w + 1 ≤ wt i from hi) (hXle _ (hyX i))) hr
    have hrX : r ∈ X w := by
      have := sub_mem hv (hSle w hu)
      rwa [add_sub_cancel_left] at this
    have hr0 : r = 0 := by
      have : r ∈ X w ⊓ Vf (w + 1) := ⟨hrX, hr'⟩
      rwa [hXinf, Submodule.mem_bot] at this
    rw [hr0, add_zero]
    exact hu
  refine ⟨s, b, wt, fun i => by rw [hb]; exact hXle _ (hyX i), fun i a ha v hv => ?_,
    fun w v => ?_⟩
  · have hv' : v ∈ Submodule.span K (b '' {i | a ≤ wt i}) := by rw [hbimg]; exact hspan a hv
    rw [b.mem_span_image] at hv'
    rw [Basis.coord_apply]
    by_contra h
    exact absurd (hv' (Finsupp.mem_support_iff.2 h)) (by simp only [Set.mem_ofPred_eq]; omega)
  · rw [hSX]
    refine ⟨fun h => ?_, hXA w v⟩
    -- `A` maps `X w` onto itself
    have hsurj : Function.Surjective ((A.restrict (hXA w)) : X w →ₗ[K] X w) :=
      LinearMap.injective_iff_surjective.1 fun u u' huu' =>
        Subtype.ext (hinj (congrArg Subtype.val huu'))
    obtain ⟨u, hu⟩ := hsurj ⟨A v, h⟩
    have : (u : V) = v := hinj (congrArg Subtype.val hu)
    exact this ▸ u.property

end AdaptedBasis

section Splitting

universe u

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type u} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V}

/-- A basis `b` of `V` with weights `wt` splitting the weight filtration of the flag `F`, with
`b(bᵢ, bⱼ) = 0` unless `wtᵢ + wtⱼ = 0`, and total weight `0`. -/
structure IsFlagSplitting (F : IsotropicFlag Q) {ι : Type*} [Fintype ι] (b : Basis ι K V)
    (wt : ι → ℤ) : Prop where
  mem : ∀ i, b i ∈ flagWt F (wt i)
  repr_eq_zero : ∀ w, ∀ v ∈ flagWt F w, ∀ i, wt i < w → b.repr v i = 0
  orth : ∀ i j, wt i + wt j ≠ 0 → bform Q (b i) (b j) = 0
  sum_wt : ∑ i, wt i = 0

/-- **A reindexed and rescaled splitting is a splitting** of the same flag. -/
theorem IsFlagSplitting.reindexUnits {Fl : IsotropicFlag Q} {ι κ : Type*} [Fintype ι]
    [Fintype κ] {b : Basis ι K V} {wt : ι → ℤ} (hs : IsFlagSplitting Fl b wt)
    (e : ι ≃ κ) (u : κ → Kˣ) : IsFlagSplitting Fl ((b.reindex e).unitsSMul u) (wt ∘ e.symm) where
  mem i := by
    rw [Basis.unitsSMul_apply, Basis.reindex_apply]
    exact Submodule.smul_mem _ _ (hs.mem _)
  repr_eq_zero w v hv i hi := by
    rw [Basis.repr_unitsSMul, Basis.repr_reindex_apply, hs.repr_eq_zero w v hv _ hi, smul_zero]
  orth i j h := by
    rw [Basis.unitsSMul_apply, Basis.unitsSMul_apply, Basis.reindex_apply, Basis.reindex_apply,
      Units.smul_def, Units.smul_def, LinearMap.map_smul₂, LinearMap.map_smul,
      hs.orth _ _ h, smul_zero, smul_zero]
  sum_wt := by
    rw [show (∑ i, (wt ∘ e.symm) i) = ∑ j, wt j from Equiv.sum_comp e.symm wt, hs.sum_wt]


theorem IsotropicFlag.flagWt_one (F : IsotropicFlag Q) : flagWt F 1 = F.top := by
  rw [F.flagWt_of_pos le_rfl, IsotropicFlag.top]
  congr 1
  ext
  simp [IsotropicFlag.idx]

theorem IsotropicFlag.flagWt_zero (F : IsotropicFlag Q) :
    flagWt F 0 = (bform Q).orthogonal F.top := by
  rw [F.flagWt_of_nonpos le_rfl, IsotropicFlag.top]
  congr 2
  ext
  simp [IsotropicFlag.idx]

/-- The steps of a flag in terms of its weight filtration: `Z_i = V_{≥ len + 1 − i}`. -/
theorem IsotropicFlag.sub_eq_flagWt (F : IsotropicFlag Q) (i : Fin (F.len + 1)) :
    F.sub i = flagWt F ((F.len : ℤ) + 1 - i) := by
  have hi2 := i.2
  by_cases hi : (i : ℕ) = 0
  · rw [show i = 0 from Fin.ext hi, F.sub_zero, F.flagWt_eq_bot (by simp)]
  · rw [F.flagWt_of_pos (by omega)]
    congr 1
    ext
    simp only [IsotropicFlag.idx]
    omega

/-- An element of `GSpin(V)` acting trivially on the graded pieces of the weight filtration of a
flag (both `P(g) − 1` and `P(g⁻¹) − 1` raise weights) lies in `K^× · N_F` (`flagUnipSO`). -/
theorem mem_flagUnipSO_of_raisesFil {F : IsotropicFlag Q} {g : GSpin Q}
    (hA : RaisesFil (flagWt F) ((specP Q g : V →ₗ[K] V) - LinearMap.id))
    (hB : RaisesFil (flagWt F) ((specP Q g⁻¹ : V →ₗ[K] V) - LinearMap.id)) :
    g ∈ flagUnipSO F := by
  have keep : ∀ {g : GSpin Q},
      RaisesFil (flagWt F) ((specP Q g : V →ₗ[K] V) - LinearMap.id) →
      ∀ w, ∀ v ∈ flagWt F w, specP Q g v ∈ flagWt F w := by
    intro g h w v hv
    have h1 := F.flagWt_anti (show w ≤ w + 1 by omega) (h w v hv)
    have : specP Q g v =
        v + (((specP Q g : V →ₗ[K] V) - LinearMap.id : V →ₗ[K] V) v) := by simp
    rw [this]; exact add_mem hv h1
  refine ⟨fun i => le_antisymm ?_ ?_, fun i v hv => ?_, fun v hv => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    rw [F.sub_eq_flagWt] at hv ⊢
    exact keep hA _ v hv
  · intro v hv
    refine ⟨specP Q g⁻¹ v, ?_, specP_inv_apply_apply g v⟩
    rw [F.sub_eq_flagWt] at hv ⊢
    exact keep hB _ v hv
  · rw [F.sub_eq_flagWt] at hv ⊢
    have := hA _ v hv
    simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at this
    convert this using 2
    simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring
  · rw [← F.flagWt_zero] at hv
    rw [← F.flagWt_one]
    have := hA _ v hv
    simpa using this

/-- Elements of `P_F` preserve every step `V_{≥w}` of the weight filtration. -/
theorem flagStab_mapsTo_flagWt {F : IsotropicFlag Q} {g : GSpin Q} (hg : g ∈ flagStab F) (w : ℤ)
    {v : V} (hv : v ∈ flagWt F w) : specP Q g v ∈ flagWt F w := by
  by_cases hw : 1 ≤ w
  · rw [F.flagWt_of_pos hw] at hv ⊢
    exact flagStab_mapsTo hg _ hv
  · rw [F.flagWt_of_nonpos (by omega)] at hv ⊢
    intro t ht
    have ht' : specP Q g⁻¹ t ∈ F.sub (F.idx (F.len + w)) :=
      flagStab_mapsTo ((flagStab F).inv_mem hg) _ ht
    rw [← specP_inv_apply_apply g t, bform_specP]
    exact hv _ ht'

variable [FiniteDimensional K V]

/-- **A flag splitting adapted to a nondegenerate subspace orthogonal to the flag and to a
semisimple element of the flag stabilizer**: as in `exists_flagSplitting_of_orth`, and moreover
`P(g)` maps each weight space `span {bᵢ : wtᵢ = w}` into itself, for `g ∈ P_F` with `P(g)`
semisimple and preserving `Wt`.  Take the adapted basis `eᵢ` of `Z` with `P(g)`-stable weight
spans (`exists_adapted_basis_of_isSemisimple`) and extend the coordinates of `Z` by `0` on a
`P(g)`-stable complement `D ⊇ Wt` of `Z`; then `span f` is `P(g)`-stable, and so is
`X = (Z + span f)ᗮ`. -/
theorem exists_flagSplitting_of_orth_of_mem_flagStab (hQ : IsNondeg Q) (F : IsotropicFlag Q)
    (Wt : Submodule K V) (horth : ∀ w ∈ Wt, ∀ z ∈ F.top, bform Q w z = 0)
    (hnd : ∀ w ∈ Wt, (∀ w' ∈ Wt, bform Q w w' = 0) → w = 0) {g : GSpin Q}
    (hg : g ∈ flagStab F) (hgss : Module.End.IsSemisimple (specP Q g : V →ₗ[K] V))
    (hgW : ∀ w ∈ Wt, specP Q g w ∈ Wt) :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι) (b : Basis ι K V) (wt : ι → ℤ),
      IsFlagSplitting F b wt ∧ (∀ w ∈ Wt, ∀ i, wt i ≠ 0 → b.repr w i = 0) ∧
      Fintype.card {i // wt i = 0} + 2 * finrank K F.top = finrank K V ∧
      ∀ i j, wt i ≠ wt j → b.repr (specP Q g (b j)) i = 0 := by
  classical
  set Z := F.top with hZdef
  have hZiso : IsTotallyIsotropic Q Z := F.isotropic _
  have hBZ : ∀ {x y : V}, x ∈ Z → y ∈ Z → bform Q x y = 0 := fun hx hy =>
    bform_eq_zero_of_isTotallyIsotropic hZiso hx hy
  have hsymm : ∀ x y : V, bform Q x y = bform Q y x := bform_comm Q
  -- `P(g)` and `P(g⁻¹)`
  have hinvA : ∀ v, specP Q g⁻¹ (specP Q g v) = v := fun v => by simp
  have hadj : ∀ u v, bform Q u (specP Q g v) = bform Q (specP Q g⁻¹ u) v := fun u v => by
    rw [← bform_specP g⁻¹ u (specP Q g v), hinvA]
  have hstab_inv : ∀ P : Submodule K V, (∀ v ∈ P, specP Q g v ∈ P) →
      ∀ v ∈ P, specP Q g⁻¹ v ∈ P := by
    intro P hP v hv
    have hsurj : Function.Surjective ((specP Q g : V →ₗ[K] V).restrict hP) :=
      LinearMap.injective_iff_surjective.1 fun u u' h =>
        Subtype.ext ((specP Q g).injective (congrArg Subtype.val h))
    obtain ⟨u, hu⟩ := hsurj ⟨v, hv⟩
    have hu' : specP Q g (u : V) = v := congrArg Subtype.val hu
    rw [← hu', hinvA]
    exact u.property
  have hAZ : ∀ z ∈ Z, specP Q g z ∈ Z := fun z hz => flagStab_mapsTo hg _ hz
  have hAZ' : ∀ z ∈ Z, specP Q g⁻¹ z ∈ Z := hstab_inv Z hAZ
  -- an adapted basis of `Z` with `P(g)`-stable weight spans
  let AZ : Z →ₗ[K] Z := (specP Q g : V →ₗ[K] V).restrict hAZ
  let Vf : ℤ → Submodule K Z := fun w => (flagWt F w).comap Z.subtype
  obtain ⟨s, e, wtE, he, hcoordE, heA⟩ := exists_adapted_basis_of_isSemisimple (Vf := Vf)
    (fun a b' h => Submodule.comap_mono (F.flagWt_anti h)) (F.len + 1)
    (by
      simp only [Vf]
      rw [F.flagWt_eq_top (by push_cast; omega), Submodule.comap_top])
    (by
      simp only [Vf]
      rw [F.flagWt_eq_bot (by push_cast; omega), Submodule.comap_bot, Submodule.ker_subtype])
    (A := AZ) (hgss.restrict ((Module.End.mem_invtSubmodule _).2 hAZ))
    (fun u u' h => Subtype.ext ((specP Q g).injective (congrArg Subtype.val h)))
    (fun w z hz => flagStab_mapsTo_flagWt hg w hz)
  have : Fintype s := FiniteDimensional.fintypeBasisIndex e
  have he' : ∀ i, ((e i : Z) : V) ∈ flagWt F (wtE i) := he
  have hcoordV : ∀ i a, wtE i < a → ∀ z : Z, (z : V) ∈ flagWt F a → e.coord i z = 0 :=
    fun i a ha z hz => hcoordE i a ha z hz
  have hwt1 : ∀ i, 1 ≤ wtE i := by
    intro i
    by_contra h
    have h0 := hcoordV i 1 (by omega) (e i) (by rw [F.flagWt_one]; exact (e i).2)
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same] at h0
    exact one_ne_zero h0
  -- `z = ∑ coord_l(z) e_l` in `V`
  have hZsum : ∀ z : Z, (z : V) = ∑ l, e.coord l z • ((e l : Z) : V) := by
    intro z
    have h := congrArg Subtype.val (e.sum_repr z)
    rw [Submodule.coe_sum] at h
    simp only [Submodule.coe_smul] at h
    simp only [Basis.coord_apply]
    exact h.symm
  -- the weight spans of `e` are stable under `P(g)` and `P(g⁻¹)`
  have hcoord_span : ∀ (u : Z) (n : s), u ∈ Submodule.span K (e '' {i | wtE i = wtE n}) →
      ∀ i, wtE i ≠ wtE n → e.coord i u = 0 := by
    intro u n hu i hi
    rw [e.mem_span_image] at hu
    rw [Basis.coord_apply]
    by_contra h
    exact hi (hu (Finsupp.mem_support_iff.2 h))
  have he_mem : ∀ n : s, e n ∈ Submodule.span K (e '' {i | wtE i = wtE n}) :=
    fun n => Submodule.subset_span ⟨n, rfl, rfl⟩
  have hAe : ∀ n i, wtE i ≠ wtE n → e.coord i (AZ (e n)) = 0 := fun n i hi =>
    hcoord_span _ n ((heA _ _).2 (he_mem n)) i hi
  have hAe' : ∀ n i, wtE i ≠ wtE n →
      e.coord i ⟨specP Q g⁻¹ (e n), hAZ' _ (e n).property⟩ = 0 := by
    intro n i hi
    refine hcoord_span _ n ((heA _ _).1 ?_) i hi
    convert he_mem n using 1
    exact Subtype.ext (specP_inv_apply_apply g _)
  -- dual vectors
  have hZW : ∀ {z : V}, z ∈ Z → z ∈ Wt → z = 0 := fun hz hw =>
    hnd _ hw fun w' hw' => by rw [hsymm]; exact horth w' hw' _ hz
  -- a `P(g)`-stable complement `D ⊇ Wt` of `Z`
  obtain ⟨D₀, hD₀, hD₀c⟩ := Module.End.isSemisimple_iff.1 hgss (Z ⊔ Wt)
    ((Module.End.mem_invtSubmodule _).2 (sup_le (fun z hz => Submodule.mem_sup_left (hAZ z hz))
      fun w hw => Submodule.mem_sup_right (hgW w hw)))
  set D := Wt ⊔ D₀ with hDdef
  have hZD : IsCompl Z D := by
    refine ⟨Submodule.disjoint_def.2 fun z hz hzD => ?_, codisjoint_iff.2 ?_⟩
    · obtain ⟨w, hw, d, hd, rfl⟩ := Submodule.mem_sup.1 hzD
      have hd0 : d = 0 := Submodule.disjoint_def.1 hD₀c.disjoint d (by
        rw [show d = (w + d) - w by abel]
        exact sub_mem (Submodule.mem_sup_left hz) (Submodule.mem_sup_right hw)) hd
      subst hd0
      rw [add_zero] at hz ⊢
      exact hZW hz hw
    · rw [← sup_assoc]; exact codisjoint_iff.1 hD₀c.codisjoint
  have hAD : ∀ v ∈ D, specP Q g v ∈ D := fun v hv => by
    obtain ⟨w, hw, d, hd, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    exact add_mem (Submodule.mem_sup_left (hgW w hw))
      (Submodule.mem_sup_right ((Module.End.mem_invtSubmodule _).1 hD₀ hd))
  have hAD' : ∀ v ∈ D, specP Q g⁻¹ v ∈ D := hstab_inv D hAD
  -- the projection onto `Z` along `D`
  let πZ : V →ₗ[K] Z := Z.projectionOnto D hZD
  have hπZ : ∀ z : Z, πZ z = z := Submodule.projectionOnto_apply_left hZD
  have hπD : ∀ v ∈ D, πZ v = 0 := fun v hv =>
    (Submodule.projectionOnto_apply_eq_zero_iff hZD).2 hv
  have hπsub : ∀ v, v - (πZ v : V) ∈ D := fun v =>
    (Submodule.projectionOnto_apply_eq_zero_iff hZD).1 (by rw [map_sub, hπZ, sub_self])
  -- extend `coord_i` from `Z` by zero on `D`
  let φ : s → V →ₗ[K] K := fun i => e.coord i ∘ₗ πZ
  have hφ : ∀ i, φ i ∘ₗ Z.subtype = e.coord i := fun i =>
    LinearMap.ext fun z => by simp [φ, hπZ]
  have hφD : ∀ i, ∀ v ∈ D, φ i v = 0 := fun i v hv => by
    simp only [φ, LinearMap.comp_apply, hπD v hv, map_zero]
  have hφW : ∀ i, ∀ w ∈ Wt, φ i w = 0 := fun i w hw => hφD i w (Submodule.mem_sup_left hw)
  let f' : s → V := fun i => ((bform Q).toDual hQ).symm (φ i)
  have hf'z : ∀ i (z : Z), bform Q (f' i) z = e.coord i z := by
    intro i z
    exact (LinearMap.BilinForm.apply_toDual_symm_apply (hB := hQ) _ _).trans congr($(hφ i) z)
  have hf'W : ∀ i, ∀ w ∈ Wt, bform Q (f' i) w = 0 := fun i w hw =>
    (LinearMap.BilinForm.apply_toDual_symm_apply (hB := hQ) _ _).trans (hφW i w hw)
  have hf'v : ∀ i v, bform Q (f' i) v = φ i v := fun i v =>
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := hQ) _ _
  let f : s → V := fun i => f' i - (⅟2 : K) • ∑ l, bform Q (f' l) (f' i) • ((e l : Z) : V)
  have hfz : ∀ i (z : Z), bform Q (f i) z = e.coord i z := by
    intro i z
    simp only [f, map_sub, map_smul, map_sum, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, hBZ (e _).2 z.2, smul_zero, Finset.sum_const_zero,
      sub_zero, hf'z]
  have hcoord_e : ∀ i l, e.coord i (e l) = if l = i then 1 else 0 := by
    intro i l
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  have hfe : ∀ i l, bform Q (f i) (e l) = if l = i then 1 else 0 := fun i l => by
    rw [hfz, hcoord_e]
  have hff : ∀ i j, bform Q (f i) (f j) = 0 := by
    intro i j
    have h1 : ∀ x : V, bform Q (f i) x = bform Q (f' i) x -
        (⅟2 : K) * ∑ l, bform Q (f' l) (f' i) * bform Q (e l) x := by
      intro x
      simp only [f, map_sub, map_smul, map_sum, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, smul_eq_mul]
    have h2 : ∀ l, bform Q (e l) (f j) = if l = j then 1 else 0 := fun l => by
      rw [hsymm, hfe]
    have h3 : bform Q (f' i) (f j) = bform Q (f' i) (f' j) -
        (⅟2 : K) * bform Q (f' j) (f' i) := by
      have : bform Q (f' i) (f j) = bform Q (f' i) (f' j) -
          (⅟2 : K) * ∑ l, bform Q (f' l) (f' j) * bform Q (f' i) (e l) := by
        simp only [f, map_sub, map_smul, map_sum, smul_eq_mul]
      rw [this]
      simp only [hf'z, hcoord_e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      rw [hsymm (f' i) (f' j)]
    rw [h1, h3]
    simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsymm (f' j) (f' i)]
    have : (⅟2 : K) + ⅟2 = 1 := by rw [← two_mul, mul_invOf_self]
    linear_combination (-(bform Q (f' i) (f' j))) * this
  -- `fⱼ = f'ⱼ − ½ π(f'ⱼ)`
  have hfπ : ∀ j, f j = f' j - (⅟2 : K) • (πZ (f' j) : V) := fun j => by
    simp only [f, hf'v]
    rw [hZsum (πZ (f' j))]
    rfl
  -- `P(h)` preserves `span f` for `h = g, g⁻¹`
  have hfspan : ∀ h : GSpin Q, (∀ z ∈ Z, specP Q h z ∈ Z) → (∀ v ∈ D, specP Q h v ∈ D) →
      (∀ v ∈ D, specP Q h⁻¹ v ∈ D) → ∀ j, specP Q h (f j) ∈ Submodule.span K (Set.range f) := by
    intro h hhZ hhD hhD' j
    -- `P(h)` commutes with the projection onto `Z` along `D`
    have hcomm : ∀ v, (πZ (specP Q h v) : V) = specP Q h (πZ v) := fun v => by
      have h1 : specP Q h v = specP Q h (πZ v) + specP Q h (v - πZ v) := by
        rw [← map_add, add_sub_cancel]
      rw [h1, map_add, hπD _ (hhD _ (hπsub v)), add_zero,
        Submodule.projectionOnto_apply_of_mem_left hZD (hhZ _ (πZ v).property)]
    -- `P(h) f'ⱼ = ∑ₙ φⱼ(P(h⁻¹) eₙ) f'ₙ`
    set c : s → K := fun n => φ j (specP Q h⁻¹ (e n : V)) with hc
    have hf'h : specP Q h (f' j) = ∑ n, c n • f' n := by
      apply ((bform Q).toDual hQ).injective
      refine LinearMap.ext fun v => ?_
      change bform Q (specP Q h (f' j)) v = bform Q (∑ n, c n • f' n) v
      have lhs : bform Q (specP Q h (f' j)) v = φ j (specP Q h⁻¹ v) := by
        conv_lhs => rw [← specP_inv_apply_apply h v]
        rw [bform_specP, hf'v]
      have hv : specP Q h⁻¹ v = specP Q h⁻¹ (πZ v) + specP Q h⁻¹ (v - πZ v) := by
        rw [← map_add, add_sub_cancel]
      have rhs : φ j (specP Q h⁻¹ v) = ∑ n, e.coord n (πZ v) * c n := by
        rw [hv, map_add, hφD j _ (hhD' _ (hπsub v)), add_zero, hZsum (πZ v)]
        simp only [map_sum, map_smul, smul_eq_mul, c]
      rw [lhs, rhs]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hf'v,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun n _ => mul_comm _ _
    have hfh : specP Q h (f j) = ∑ n, c n • f n := by
      rw [hfπ, map_sub, map_smul, ← hcomm, hf'h]
      simp only [hfπ, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, smul_sub,
        Finset.sum_sub_distrib, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun n _ => smul_comm _ _ _
    rw [hfh]
    exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  have hAf : ∀ j, specP Q g (f j) ∈ Submodule.span K (Set.range f) := hfspan g hAZ hAD hAD'
  have hAf' : ∀ j, specP Q g⁻¹ (f j) ∈ Submodule.span K (Set.range f) :=
    hfspan g⁻¹ hAZ' hAD' (by rw [inv_inv]; exact hAD)
  have hspanf : ∀ ψ : V →ₗ[K] K, (∀ n, ψ (f n) = 0) →
      ∀ v ∈ Submodule.span K (Set.range f), ψ v = 0 :=
    fun ψ hψ v hv => LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker ψ)).2
      (by rintro _ ⟨n, rfl⟩; exact LinearMap.mem_ker.2 (hψ n)) hv)
  have hfAe : ∀ i n, wtE i ≠ wtE n → bform Q (f i) (specP Q g (e n)) = 0 := fun i n hi =>
    (hfz i (AZ (e n))).trans (hAe n i hi)
  have hfAe' : ∀ i n, wtE i ≠ wtE n → bform Q (f i) (specP Q g⁻¹ (e n)) = 0 := fun i n hi =>
    (hfz i ⟨_, hAZ' _ (e n).property⟩).trans (hAe' n i hi)
  -- the complement `X`
  let πX : V →ₗ[K] (s → K) × (s → K) :=
    LinearMap.prod (LinearMap.pi fun i => bform Q (e i)) (LinearMap.pi fun i => bform Q (f i))
  let X := LinearMap.ker πX
  have hX : ∀ {x : V}, x ∈ X ↔ (∀ i, bform Q (e i) x = 0) ∧ ∀ i, bform Q (f i) x = 0 := by
    intro x
    simp [X, πX, funext_iff]
  have hXZ : ∀ {x : V}, x ∈ X → ∀ z : Z, bform Q z x = 0 := by
    intro x hx z
    rw [hZsum z]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      (hX.1 hx).1, smul_zero, Finset.sum_const_zero]
  have hAX : ∀ x ∈ X, specP Q g x ∈ X := fun x hx => hX.2
    ⟨fun i => by rw [hadj]; exact hXZ hx ⟨_, hAZ' _ (e i).property⟩,
      fun i => by
        rw [hadj]
        exact hspanf ((bform Q).flip x) (fun n => (hX.1 hx).2 n) _ (hAf' i)⟩
  let bX := Module.finBasis K X
  -- the family
  let c : s ⊕ s ⊕ Fin (finrank K X) → V := fun x => match x with
    | Sum.inl i => e i
    | Sum.inr (Sum.inl i) => f i
    | Sum.inr (Sum.inr k) => bX k
  have hef : ∀ i j, bform Q (e i) (f j) = if i = j then 1 else 0 := fun i j => by
    rw [hsymm, hfe]
  have hli : LinearIndependent K c := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hpair : ∀ y : V, ∑ x, g x * bform Q y (c x) = 0 := by
      intro y
      have := congrArg (bform Q y) hg
      simpa [map_sum, map_smul] using this
    have hA : ∀ j, g (Sum.inr (Sum.inl j)) = 0 := by
      intro j
      have h := hpair (e j)
      simp only [Fintype.sum_sum_type, c, hBZ (e j).2 (e _).2, hef, (hX.1 (bX _).2).1, mul_zero,
        Finset.sum_const_zero, zero_add, add_zero, mul_ite, mul_one, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true] at h
      exact h
    have hB : ∀ j, g (Sum.inl j) = 0 := by
      intro j
      have h := hpair (f j)
      simp only [Fintype.sum_sum_type, c, hfe, hff, (hX.1 (bX _).2).2, mul_zero,
        Finset.sum_const_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true] at h
      exact h
    have hC : ∀ k, g (Sum.inr (Sum.inr k)) = 0 := by
      have h0 : ∑ k, g (Sum.inr (Sum.inr k)) • ((bX k : X) : V) = 0 := by
        simpa [Fintype.sum_sum_type, c, hA, hB] using hg
      have h1 : ∑ k, g (Sum.inr (Sum.inr k)) • bX k = 0 := by
        apply Subtype.ext
        simpa [Submodule.coe_sum] using h0
      exact (Fintype.linearIndependent_iff.1 bX.linearIndependent) _ h1
    rintro (j | j | k)
    exacts [hB j, hA j, hC k]
  -- decomposition
  have hproj : ∀ v : V, v - ∑ i, bform Q (f i) v • ((e i : Z) : V) -
      ∑ i, bform Q (e i) v • f i ∈ X := by
    intro v
    rw [hX]
    constructor
    · intro j
      simp only [map_sub, map_sum, map_smul, smul_eq_mul, hBZ (e j).2 (e _).2, mul_zero,
        Finset.sum_const_zero, sub_zero, hef, mul_ite, mul_one, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, sub_self]
    · intro j
      simp only [map_sub, map_sum, map_smul, smul_eq_mul, hfe, hff, mul_zero,
        Finset.sum_const_zero, mul_ite, mul_one, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, sub_self]
  have hsp : ⊤ ≤ Submodule.span K (Set.range c) := by
    intro v _
    have hx := hproj v
    have hv : v = ∑ i, bform Q (f i) v • c (Sum.inl i) + ∑ i, bform Q (e i) v • c (Sum.inr
        (Sum.inl i)) + ((⟨_, hx⟩ : X) : V) := by
      simp only [c]; abel
    rw [hv]
    refine add_mem (add_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨Sum.inl i, rfl⟩)) (sum_mem fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Sum.inr (Sum.inl i), rfl⟩))) ?_
    have : ((⟨_, hx⟩ : X) : V) = ∑ k, bX.repr ⟨_, hx⟩ k • c (Sum.inr (Sum.inr k)) := by
      have h := congrArg Subtype.val (bX.sum_repr ⟨_, hx⟩)
      rw [Submodule.coe_sum] at h
      simp only [Submodule.coe_smul] at h
      exact h.symm
    rw [this]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inr k), rfl⟩)
  let b := Basis.mk hli hsp
  have hb : ∀ x, b x = c x := fun x => Basis.mk_apply hli hsp x
  let wt : s ⊕ s ⊕ Fin (finrank K X) → ℤ := fun x => match x with
    | Sum.inl i => wtE i
    | Sum.inr (Sum.inl i) => -wtE i
    | Sum.inr (Sum.inr _) => 0
  -- coefficients
  have hpairb : ∀ (y v : V), bform Q y v = ∑ x, b.repr v x * bform Q y (c x) := by
    intro y v
    conv_lhs => rw [← b.sum_repr v]
    simp [map_sum, map_smul, hb]
  have hrepr_f : ∀ v i, b.repr v (Sum.inr (Sum.inl i)) = bform Q (e i) v := by
    intro v i
    rw [hpairb]
    simp only [Fintype.sum_sum_type, c, hBZ (e i).2 (e _).2, hef, (hX.1 (bX _).2).1, mul_zero,
      Finset.sum_const_zero, zero_add, add_zero, mul_ite, mul_one, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hrepr_e : ∀ v i, b.repr v (Sum.inl i) = bform Q (f i) v := by
    intro v i
    rw [hpairb]
    simp only [Fintype.sum_sum_type, c, hfe, hff, (hX.1 (bX _).2).2, mul_zero,
      Finset.sum_const_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hrepr_Z : ∀ (z : Z) k, b.repr z (Sum.inr (Sum.inr k)) = 0 := by
    intro z k
    rw [hZsum z]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    have : ((e l : Z) : V) = b (Sum.inl l) := (hb (Sum.inl l)).symm
    rw [this, b.repr_self, Finsupp.single_apply, ite_eq_right (by simp), smul_zero]
  have hrepr_fspan : ∀ v ∈ Submodule.span K (Set.range f), ∀ k,
      b.repr v (Sum.inr (Sum.inr k)) = 0 := fun v hv k =>
    hspanf (b.coord (Sum.inr (Sum.inr k))) (fun n => by
      rw [Basis.coord_apply,
        show f n = b (Sum.inr (Sum.inl n)) from (hb (Sum.inr (Sum.inl n))).symm, b.repr_self,
        Finsupp.single_apply, ite_eq_right (by simp)]) v hv
  have hle_Z : ∀ {w : ℤ}, 1 ≤ w → ∀ {v : V}, v ∈ flagWt F w → v ∈ Z := by
    intro w hw v hv
    show v ∈ F.top
    rw [← F.flagWt_one]; exact F.flagWt_anti hw hv
  have hfW : ∀ i, ∀ w ∈ Wt, bform Q (f i) w = 0 := fun i w hw => by
    simp only [f, map_sub, map_smul, map_sum, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, hf'W i w hw, smul_eq_mul]
    simp [hsymm _ w, horth w hw _ (e _).2]
  have hWX : Wt ≤ X := fun w hw =>
    hX.2 ⟨fun i => by rw [hsymm]; exact horth w hw _ (e i).2, fun i => hfW i w hw⟩
  have hcard : Fintype.card s = finrank K Z := (finrank_eq_card_basis e).symm
  have hwt1' : ∀ i, wtE i ≠ 0 := fun i => by have := hwt1 i; omega
  have hwt1'' : ∀ i, -wtE i ≠ 0 := fun i => by have := hwt1 i; omega
  have hcard0 : Fintype.card {i // wt i = 0} = finrank K X := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [wt, hwt1', hwt1'']
  have hdimV : Fintype.card {i // wt i = 0} + 2 * finrank K Z = finrank K V := by
    rw [hcard0, finrank_eq_card_basis b, ← hcard]
    simp only [Fintype.card_sum, Fintype.card_fin]
    ring
  have hrepr_W : ∀ w ∈ Wt, ∀ i, wt i ≠ 0 → b.repr w i = 0 := by
    intro w hw
    rintro (i | i | k) hi
    · rw [hrepr_e]; exact (hX.1 (hWX hw)).2 i
    · rw [hrepr_f]; exact (hX.1 (hWX hw)).1 i
    · exact absurd rfl hi
  refine ⟨_, inferInstance, inferInstance, b, wt, ⟨?_, ?_, ?_, ?_⟩, hrepr_W, hdimV, ?_⟩
  · rintro (i | i | k) <;> rw [hb]
    · exact he' i
    · show f i ∈ flagWt F (-wtE i)
      rw [F.flagWt_neg_eq_orthogonal (by have := hwt1 i; omega)]
      intro y hy
      rw [hsymm, hfz i ⟨y, hle_Z (by have := hwt1 i; omega) hy⟩]
      exact hcoordV i _ (by omega) _ hy
    · show (bX k : V) ∈ flagWt F 0
      rw [F.flagWt_zero]
      intro y hy
      exact hXZ (bX k).2 ⟨y, hy⟩
  · intro w v hv
    rintro (i | i | k) hi
    · have hi : wtE i < w := hi
      rw [hrepr_e, hfz i ⟨v, hle_Z (by have := hwt1 i; omega) hv⟩]
      exact hcoordV i w hi _ hv
    · have hi : -wtE i < w := hi
      rw [hrepr_f]
      exact F.bform_flagWt (by omega) (he' i) hv
    · have hi : (0 : ℤ) < w := hi
      exact hrepr_Z ⟨v, hle_Z (by omega) hv⟩ k
  · rintro (i | i | k) (j | j | l) hij <;> rw [hb, hb]
    · exact hBZ (e i).2 (e j).2
    · show bform Q (e i) (f j) = 0
      rw [hef, ite_eq_right]
      rintro rfl; exact hij (by simp [wt])
    · exact (hX.1 (bX l).2).1 i
    · show bform Q (f i) (e j) = 0
      rw [hfe, ite_eq_right]
      rintro rfl; exact hij (by simp [wt])
    · exact hff i j
    · exact (hX.1 (bX l).2).2 i
    · show bform Q (bX k) (e j) = 0
      rw [hsymm]; exact (hX.1 (bX k).2).1 j
    · show bform Q (bX k) (f j) = 0
      rw [hsymm]; exact (hX.1 (bX k).2).2 j
    · exact absurd (by simp [wt]) hij
  · simp [wt, Fintype.sum_sum_type]
  · rintro (i | i | k) (j | j | l) hij <;> rw [hb]
    · rw [hrepr_e]; exact hfAe i j hij
    · rw [hrepr_e]; exact hspanf (bform Q (f i)) (hff i) _ (hAf j)
    · rw [hrepr_e]; exact (hX.1 (hAX _ (bX l).property)).2 i
    · rw [hrepr_f]; exact hBZ (e i).property (hAZ _ (e j).property)
    · rw [hrepr_f, hadj, hsymm]
      refine hfAe' j i fun h => hij ?_
      change -wtE i = -wtE j
      rw [h]
    · rw [hrepr_f]; exact (hX.1 (hAX _ (bX l).property)).1 i
    · exact hrepr_Z ⟨_, hAZ _ (e j).property⟩ k
    · exact hrepr_fspan _ (hAf j) k
    · exact absurd rfl hij

/-- **A flag splitting adapted to a nondegenerate subspace orthogonal to the flag**: for a
nondegenerate subspace `Wt` orthogonal to the top `Z` of the flag there is a splitting `(b, wt)` of
the flag such that every vector of `Wt` has weight-zero coordinates only, and the number of
weight-zero basis vectors is `dim V − 2 dim Z`.  Take an adapted basis `eᵢ` of `Z`, dual vectors
`fᵢ` chosen in `Wtᗮ` (extend the coordinates of `Z` by `0` on `Wt`, then correct to make the `fᵢ`
isotropic), and a basis of `X = (Z + span f)ᗮ ⊇ Wt`. -/
theorem exists_flagSplitting_of_orth (hQ : IsNondeg Q) (F : IsotropicFlag Q)
    (Wt : Submodule K V) (horth : ∀ w ∈ Wt, ∀ z ∈ F.top, bform Q w z = 0)
    (hnd : ∀ w ∈ Wt, (∀ w' ∈ Wt, bform Q w w' = 0) → w = 0) :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι) (b : Basis ι K V) (wt : ι → ℤ),
      IsFlagSplitting F b wt ∧ (∀ w ∈ Wt, ∀ i, wt i ≠ 0 → b.repr w i = 0) ∧
      Fintype.card {i // wt i = 0} + 2 * finrank K F.top = finrank K V := by
  obtain ⟨ι, hι, hd, b, wt, hs, hW, hdim, -⟩ := exists_flagSplitting_of_orth_of_mem_flagStab hQ F
    Wt horth hnd (g := 1) (flagStab F).one_mem
    (by rw [map_one]; exact Module.End.isSemisimple_id) (fun w hw => by rwa [map_one])
  exact ⟨ι, hι, hd, b, wt, hs, hW, hdim⟩

/-- **A splitting of the weight filtration of an isotropic flag**: the case `Wt = 0` of
`exists_flagSplitting_of_orth`. -/
theorem exists_flagSplitting (hQ : IsNondeg Q) (F : IsotropicFlag Q) :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι) (b : Basis ι K V) (wt : ι → ℤ),
      IsFlagSplitting F b wt := by
  obtain ⟨ι, hι, hd, b, wt, hs, -⟩ := exists_flagSplitting_of_orth hQ F ⊥
    (fun w hw z _ => by rw [(Submodule.mem_bot K).1 hw, map_zero, LinearMap.zero_apply])
    (fun w hw _ => (Submodule.mem_bot K).1 hw)
  exact ⟨ι, hι, hd, b, wt, hs⟩

end Splitting

/-! ## 2. The cocharacter and the Levi decomposition -/

section Levi

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V} {F : IsotropicFlag Q}
variable {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}

/-- In a splitting basis, `V_{≥w}` consists of the vectors with no coordinates of weight `< w`. -/
theorem IsFlagSplitting.mem_flagWt_iff (hs : IsFlagSplitting F b wt) {w : ℤ} {v : V} :
    v ∈ flagWt F w ↔ ∀ i, wt i < w → b.repr v i = 0 := by
  refine ⟨fun hv i hi => hs.repr_eq_zero w v hv i hi, fun h => ?_⟩
  rw [← b.sum_repr v]
  refine sum_mem fun i _ => ?_
  by_cases hi : wt i < w
  · rw [h i hi, zero_smul]; exact zero_mem _
  · exact Submodule.smul_mem _ _ (F.flagWt_anti (by omega) (hs.mem i))

variable (b wt) in
/-- `x` is homogeneous of weight `w`: its coordinates of weight `≠ w` vanish, i.e. `x` lies in the
span of the `bᵢ` with `wtᵢ = w`. -/
def IsHomog (x : V) (w : ℤ) : Prop := ∀ i, wt i ≠ w → b.repr x i = 0

theorem IsFlagSplitting.mem_flagWt_of_isHomog (hs : IsFlagSplitting F b wt) {x : V} {w : ℤ}
    (hx : IsHomog b wt x w) : x ∈ flagWt F w :=
  hs.mem_flagWt_iff.2 fun i hi => hx i (by omega)

/-- Homogeneous vectors of weights `a`, `c` with `a + c ≠ 0` are orthogonal, when the basis
vectors are (`b(bᵢ, bⱼ) = 0` unless `wtᵢ + wtⱼ = 0`). -/
theorem bform_eq_zero_of_isHomog_of_orth
    (horth : ∀ i j, wt i + wt j ≠ 0 → bform Q (b i) (b j) = 0) {x y : V}
    {a c : ℤ} (hx : IsHomog b wt x a) (hy : IsHomog b wt y c) (hac : a + c ≠ 0) :
    bform Q x y = 0 := by
  rw [← b.sum_repr x, ← b.sum_repr y, LinearMap.BilinForm.sum_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [LinearMap.BilinForm.sum_right]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
  by_cases hi : wt i = a
  · by_cases hj : wt j = c
    · rw [horth i j (by omega), mul_zero, mul_zero]
    · rw [hy j hj, zero_mul, mul_zero]
  · rw [hx i hi, zero_mul]

theorem IsFlagSplitting.bform_eq_zero_of_isHomog (hs : IsFlagSplitting F b wt) {x y : V}
    {a c : ℤ} (hx : IsHomog b wt x a) (hy : IsHomog b wt y c) (hac : a + c ≠ 0) :
    bform Q x y = 0 :=
  bform_eq_zero_of_isHomog_of_orth hs.orth hx hy hac

omit [Invertible (2 : K)] [Fintype ι] in
/-- An endomorphism preserving the weights of the basis vectors preserves homogeneity. -/
theorem isHomog_apply [Finite ι] {A : V →ₗ[K] V} (hA : ∀ j, IsHomog b wt (A (b j)) (wt j))
    {v : V} {w : ℤ} (hv : IsHomog b wt v w) : IsHomog b wt (A v) w := by
  have := Fintype.ofFinite ι
  intro i hi
  rw [← b.sum_repr v, map_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases hj : wt j = w
  · rw [hA j i (by rw [hj]; exact hi), mul_zero]
  · rw [hv j hj, zero_mul]

omit [Invertible (2 : K)] [Fintype ι] in
/-- An endomorphism acting on each basis vector by a scalar depending only on its weight acts by
that scalar on every homogeneous vector. -/
theorem apply_of_isHomog [Finite ι] {E : V →ₗ[K] V} {c : ℤ → K} (hE : ∀ i, E (b i) = c (wt i) • b i)
    {v : V} {w : ℤ} (hv : IsHomog b wt v w) : E v = c w • v := by
  classical
  have := Fintype.ofFinite ι
  conv_lhs => rw [← b.sum_repr v]
  conv_rhs => rw [← b.sum_repr v]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hwi : wt i = w
  · rw [map_smul, hE, hwi, smul_comm]
  · rw [hv i hwi, zero_smul, map_zero, smul_zero]

variable (b wt) in
/-- The graded part of an endomorphism: `bⱼ ↦` the weight-`wtⱼ` part of `A bⱼ`. -/
def grEnd (A : V →ₗ[K] V) : V →ₗ[K] V :=
  b.constr K fun j => ∑ i with wt i = wt j, b.repr (A (b j)) i • b i

omit [Invertible (2 : K)] in
theorem repr_grEnd (A : V →ₗ[K] V) (j i : ι) :
    b.repr (grEnd b wt A (b j)) i = if wt i = wt j then b.repr (A (b j)) i else 0 := by
  classical
  rw [grEnd, Basis.constr_basis, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_filter]

omit [Invertible (2 : K)] in
theorem isHomog_grEnd (A : V →ₗ[K] V) (j : ι) : IsHomog b wt (grEnd b wt A (b j)) (wt j) :=
  fun i hi => by simp [repr_grEnd, hi]

theorem IsFlagSplitting.raisesFil_of_basis (hs : IsFlagSplitting F b wt) {A : V →ₗ[K] V}
    (hA : ∀ j, A (b j) ∈ flagWt F (wt j + 1)) : RaisesFil (flagWt F) A := by
  intro w v hv
  rw [← b.sum_repr v, map_sum]
  refine sum_mem fun j _ => ?_
  by_cases hj : wt j < w
  · rw [hs.repr_eq_zero w v hv j hj, zero_smul, map_zero]; exact zero_mem _
  · rw [map_smul]; exact Submodule.smul_mem _ _ (F.flagWt_anti (by omega) (hA j))

theorem IsFlagSplitting.presFil_of_basis (hs : IsFlagSplitting F b wt) {A : V →ₗ[K] V}
    (hA : ∀ j, A (b j) ∈ flagWt F (wt j)) : PresFil (flagWt F) A := by
  intro w v hv
  rw [← b.sum_repr v, map_sum]
  refine sum_mem fun j _ => ?_
  by_cases hj : wt j < w
  · rw [hs.repr_eq_zero w v hv j hj, zero_smul, map_zero]; exact zero_mem _
  · rw [map_smul]; exact Submodule.smul_mem _ _ (F.flagWt_anti (by omega) (hA j))

theorem IsFlagSplitting.presFil_grEnd (hs : IsFlagSplitting F b wt) (A : V →ₗ[K] V) :
    PresFil (flagWt F) (grEnd b wt A) :=
  hs.presFil_of_basis fun j => hs.mem_flagWt_of_isHomog (isHomog_grEnd A j)

theorem IsFlagSplitting.raisesFil_sub_grEnd (hs : IsFlagSplitting F b wt) {A : V →ₗ[K] V}
    (hA : PresFil (flagWt F) A) : RaisesFil (flagWt F) (A - grEnd b wt A) := by
  refine hs.raisesFil_of_basis fun j => hs.mem_flagWt_iff.2 fun i hi => ?_
  rw [LinearMap.sub_apply, map_sub, Finsupp.sub_apply, repr_grEnd]
  rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hi) with hi | hi
  · simp [hi.ne, hs.repr_eq_zero _ _ (hA _ _ (hs.mem j)) i hi]
  · simp [hi]

/-- Uniqueness of the graded part: a degree-preserving `M` with `A − M` raising weights is
`gr A`. -/
theorem IsFlagSplitting.grEnd_eq (hs : IsFlagSplitting F b wt) {A M : V →ₗ[K] V}
    (hM : ∀ j, IsHomog b wt (M (b j)) (wt j)) (hAM : RaisesFil (flagWt F) (A - M)) :
    grEnd b wt A = M := by
  refine b.ext fun j => b.repr.injective (Finsupp.ext fun i => ?_)
  rw [repr_grEnd]
  split_ifs with hi
  · have h := hs.mem_flagWt_iff.1 (hAM _ _ (hs.mem j)) i (by omega)
    rwa [LinearMap.sub_apply, map_sub, Finsupp.sub_apply, sub_eq_zero] at h
  · exact (hM j i hi).symm

theorem IsFlagSplitting.grEnd_comp (hs : IsFlagSplitting F b wt) {A B : V →ₗ[K] V}
    (hA : PresFil (flagWt F) A) (hB : PresFil (flagWt F) B) :
    grEnd b wt (A ∘ₗ B) = grEnd b wt A ∘ₗ grEnd b wt B := by
  refine hs.grEnd_eq (fun j => isHomog_apply (isHomog_grEnd A) (isHomog_grEnd B j)) ?_
  · have : A ∘ₗ B - grEnd b wt A ∘ₗ grEnd b wt B =
        (A - grEnd b wt A) ∘ₗ B + grEnd b wt A ∘ₗ (B - grEnd b wt B) := by
      simp only [LinearMap.sub_comp, LinearMap.comp_sub]; abel
    rw [this]
    exact ((hs.raisesFil_sub_grEnd hA).comp_presFil hB).add
      ((hs.presFil_grEnd A).comp_raisesFil (hs.raisesFil_sub_grEnd hB))

theorem IsFlagSplitting.grEnd_id (hs : IsFlagSplitting F b wt) :
    grEnd b wt (LinearMap.id : V →ₗ[K] V) = LinearMap.id :=
  hs.grEnd_eq (fun j i hi => by
    classical
    simp [show j ≠ i from fun h => hi (h ▸ rfl)]) (fun w v _ => by simp)

omit [Invertible (2 : K)] in
/-- `det (1 + N) = 1` for a nilpotent endomorphism `N`. -/
theorem _root_.LinearMap.det_id_add_of_isNilpotent [FiniteDimensional K V] {N : V →ₗ[K] V}
    (hN : IsNilpotent N) : LinearMap.det (LinearMap.id + N) = 1 := by
  have h := LinearMap.eval_charpoly (-N) (1 : K)
  rw [hN.neg.charpoly_eq_X_pow_finrank, Polynomial.eval_pow, Polynomial.eval_X, one_pow] at h
  rw [h, map_one, sub_neg_eq_add]
  rfl

/-- An endomorphism raising the weight filtration of a flag is nilpotent. -/
theorem RaisesFil.isNilpotent_flagWt {A : V →ₗ[K] V} (hA : RaisesFil (flagWt F) A) :
    IsNilpotent A :=
  hA.isNilpotent (a := -(F.len : ℤ)) (n := 2 * F.len + 1) (F.flagWt_eq_top le_rfl)
    (F.flagWt_eq_bot (by push_cast; omega))

/-- The graded part of an isometry preserving the filtration is an isometry. -/
theorem IsFlagSplitting.bform_grEnd (hs : IsFlagSplitting F b wt) {A : V →ₗ[K] V}
    (hA : PresFil (flagWt F) A) (hiso : ∀ x y, bform Q (A x) (A y) = bform Q x y) (x y : V) :
    bform Q (grEnd b wt A x) (grEnd b wt A y) = bform Q x y := by
  have key : ∀ i j, bform Q (grEnd b wt A (b i)) (grEnd b wt A (b j)) = bform Q (b i) (b j) := by
    intro i j
    by_cases hij : wt i + wt j = 0
    · have hr := hs.raisesFil_sub_grEnd hA
      have hri := hr _ _ (hs.mem i)
      have hrj := hr _ _ (hs.mem j)
      have hgi := hs.mem_flagWt_of_isHomog (isHomog_grEnd (b := b) (wt := wt) A i)
      rw [LinearMap.sub_apply] at hri hrj
      have hgj := hs.mem_flagWt_of_isHomog (isHomog_grEnd (b := b) (wt := wt) A j)
      have h := hiso (b i) (b j)
      rw [← sub_add_cancel (A (b i)) (grEnd b wt A (b i)),
        ← sub_add_cancel (A (b j)) (grEnd b wt A (b j))] at h
      simp only [map_add, LinearMap.add_apply] at h
      rw [F.bform_flagWt (by omega) hri hrj, F.bform_flagWt (by omega) hri hgj,
        F.bform_flagWt (by omega) hgi hrj] at h
      simpa using h
    · rw [hs.bform_eq_zero_of_isHomog (isHomog_grEnd A i) (isHomog_grEnd A j) hij,
        hs.orth i j hij]
  have := LinearMap.BilinForm.ext_basis (B := (bform Q).compl₁₂ (grEnd b wt A) (grEnd b wt A))
    (F₂ := bform Q) b key
  exact congr($this x y)

/-- The cocharacter `λ(τ)`, diagonal in the splitting basis: `λ(τ) bᵢ = τ^{wtᵢ} bᵢ` (meaningful for
`τ ≠ 0`). -/
def cochar (b : Basis ι K V) (wt : ι → ℤ) (τ : K) : V →ₗ[K] V :=
  b.constr K fun i => τ ^ wt i • b i

omit [Invertible (2 : K)] [Fintype ι] in
theorem cochar_basis (τ : K) (i : ι) : cochar b wt τ (b i) = τ ^ wt i • b i := by
  rw [cochar, Basis.constr_basis]

omit [Invertible (2 : K)] [Fintype ι] in
theorem cochar_mul (τ σ : K) :
    cochar b wt τ ∘ₗ cochar b wt σ = cochar b wt (τ * σ) :=
  b.ext fun i => by
    rw [LinearMap.comp_apply, cochar_basis, map_smul, cochar_basis, cochar_basis, smul_smul,
      mul_zpow, mul_comm]

omit [Invertible (2 : K)] [Fintype ι] in
theorem cochar_one : cochar b wt (1 : K) = LinearMap.id :=
  b.ext fun i => by rw [cochar_basis, one_zpow, one_smul, LinearMap.id_apply]

omit [Fintype ι] in
/-- `λ(τ)` for weights `wt` with `b(bᵢ, bⱼ) = 0` unless `wtᵢ + wtⱼ = 0` is an isometry. -/
theorem bform_cochar_of_orth (horth : ∀ i j, wt i + wt j ≠ 0 → bform Q (b i) (b j) = 0) {τ : K}
    (hτ : τ ≠ 0) (x y : V) : bform Q (cochar b wt τ x) (cochar b wt τ y) = bform Q x y := by
  have key : ∀ i j, bform Q (cochar b wt τ (b i)) (cochar b wt τ (b j)) = bform Q (b i) (b j) := by
    intro i j
    rw [cochar_basis, cochar_basis, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
    by_cases hij : wt i + wt j = 0
    · rw [← mul_assoc, ← zpow_add₀ hτ, hij, zpow_zero, one_mul]
    · rw [horth i j hij, mul_zero, mul_zero]
  have := LinearMap.BilinForm.ext_basis (B := (bform Q).compl₁₂ (cochar b wt τ) (cochar b wt τ))
    (F₂ := bform Q) b key
  exact congr($this x y)

omit [Invertible (2 : K)] in
/-- `det λ(τ) = τ^{∑ wtᵢ}`, which is `1` for total weight `0`. -/
theorem det_cochar_of_sum_eq_zero [FiniteDimensional K V] (hsum : ∑ i, wt i = 0) {τ : K}
    (hτ : τ ≠ 0) : LinearMap.det (cochar b wt τ) = 1 := by
  classical
  rw [← LinearMap.det_toMatrix b]
  have : LinearMap.toMatrix b b (cochar b wt τ) = Matrix.diagonal fun i => τ ^ wt i := by
    ext i j
    rw [LinearMap.toMatrix_apply, cochar_basis, map_smul, b.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, Matrix.diagonal_apply]
    split_ifs with h1 h2 h2 <;> simp_all [eq_comm]
  have hprod : ∀ s : Finset ι, ∏ i ∈ s, τ ^ wt i = τ ^ ∑ i ∈ s, wt i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hτ]
  rw [this, Matrix.det_diagonal, hprod, hsum, zpow_zero]

theorem IsFlagSplitting.bform_cochar (hs : IsFlagSplitting F b wt) {τ : K} (hτ : τ ≠ 0)
    (x y : V) : bform Q (cochar b wt τ x) (cochar b wt τ y) = bform Q x y :=
  bform_cochar_of_orth hs.orth hτ x y

theorem IsFlagSplitting.det_cochar [FiniteDimensional K V] (hs : IsFlagSplitting F b wt)
    {τ : K} (hτ : τ ≠ 0) : LinearMap.det (cochar b wt τ) = 1 :=
  det_cochar_of_sum_eq_zero hs.sum_wt hτ

/-- An invertible endomorphism preserving `bform Q` with determinant `1` is `P(g)` for some
`g ∈ GSpin(V)` (`gspin_specP_surjective_SO`). -/
theorem exists_specP_eq_of_det_eq_one [FiniteDimensional K V] (hQ : IsNondeg Q)
    {A B : V →ₗ[K] V}
    (hAB : A ∘ₗ B = LinearMap.id) (hBA : B ∘ₗ A = LinearMap.id)
    (hiso : ∀ x y, bform Q (A x) (A y) = bform Q x y) (hdet : LinearMap.det A = 1) :
    ∃ g : GSpin Q, (specP Q g : V →ₗ[K] V) = A := by
  obtain ⟨g, hg⟩ := gspin_specP_surjective_SO Q hQ (LinearEquiv.ofLinearMap A B hAB hBA)
    (fun v => by
      rw [← QuadraticMap.associated_eq_self_apply K Q, ← QuadraticMap.associated_eq_self_apply K Q]
      exact hiso v v) hdet
  exact ⟨g, by rw [hg]; rfl⟩

/-- **A diagonal cocharacter lifts to `GSpin(V)`**: for weights `wt` with `b(bᵢ, bⱼ) = 0` unless
`wtᵢ + wtⱼ = 0` and total weight `0`, `λ(τ) : bᵢ ↦ τ^{wtᵢ} bᵢ` is `P(T)` for some `T`. -/
theorem exists_cochar_lift_of_orth [FiniteDimensional K V] (hQ : IsNondeg Q)
    (horth : ∀ i j, wt i + wt j ≠ 0 → bform Q (b i) (b j) = 0) (hsum : ∑ i, wt i = 0) {τ : K}
    (hτ : τ ≠ 0) : ∃ T : GSpin Q, ∀ i, specP Q T (b i) = τ ^ wt i • b i := by
  obtain ⟨T, hT⟩ := exists_specP_eq_of_det_eq_one hQ
    (by rw [cochar_mul τ τ⁻¹, mul_inv_cancel₀ hτ, cochar_one])
    (by rw [cochar_mul τ⁻¹ τ, inv_mul_cancel₀ hτ, cochar_one])
    (bform_cochar_of_orth horth hτ) (det_cochar_of_sum_eq_zero hsum hτ)
  exact ⟨T, fun i => by rw [← cochar_basis, ← hT]; rfl⟩

/-- **The cocharacter** `λ(τ) : bᵢ ↦ τ^{wtᵢ} bᵢ` of `SO(V)` lifts to `GSpin(V)`. -/
theorem IsFlagSplitting.exists_cochar_lift [FiniteDimensional K V] (hQ : IsNondeg Q)
    (hs : IsFlagSplitting F b wt) {τ : K} (hτ : τ ≠ 0) :
    ∃ T : GSpin Q, ∀ i, specP Q T (b i) = τ ^ wt i • b i :=
  exists_cochar_lift_of_orth hQ hs.orth hs.sum_wt hτ

/-- **Levi decomposition of `P_F`** (Thesis §5.1.2: `P = M N`): every `p ∈ P_F` is `m y`, where
`P(m)` preserves the weight of each `bⱼ` (`P(m)` is the graded part of `P(p)`, so it commutes with
`λ(τ)`, and `m` lies in the Levi subgroup) and `P(y)`, `P(y⁻¹)` are trivial on the graded pieces of
the weight filtration, i.e. `y ∈ K^× · N_F`.  The decomposition is unique up to `K^×`. -/
theorem IsFlagSplitting.exists_levi_decomp [FiniteDimensional K V] (hQ : IsNondeg Q)
    (hs : IsFlagSplitting F b wt) {p : GSpin Q} (hp : p ∈ flagStab F) :
    ∃ m y : GSpin Q, p = m * y ∧ (∀ j, IsHomog b wt (specP Q m (b j)) (wt j)) ∧
      RaisesFil (flagWt F) ((specP Q y : V →ₗ[K] V) - LinearMap.id) ∧
      RaisesFil (flagWt F) ((specP Q y⁻¹ : V →ₗ[K] V) - LinearMap.id) := by
  set A : V →ₗ[K] V := (specP Q p : V →ₗ[K] V)
  set B : V →ₗ[K] V := (specP Q p⁻¹ : V →ₗ[K] V)
  have hA : PresFil (flagWt F) A := fun w v hv => flagStab_mapsTo_flagWt hp w hv
  have hB : PresFil (flagWt F) B := fun w v hv =>
    flagStab_mapsTo_flagWt ((flagStab F).inv_mem hp) w hv
  have hAB : A ∘ₗ B = LinearMap.id := by
    ext v; exact specP_inv_apply_apply p v
  have hBA : B ∘ₗ A = LinearMap.id := by
    ext v
    have := specP_inv_apply_apply p⁻¹ v
    rwa [inv_inv] at this
  have hgAB : grEnd b wt A ∘ₗ grEnd b wt B = LinearMap.id := by
    rw [← hs.grEnd_comp hA hB, hAB, hs.grEnd_id]
  have hgBA : grEnd b wt B ∘ₗ grEnd b wt A = LinearMap.id := by
    rw [← hs.grEnd_comp hB hA, hBA, hs.grEnd_id]
  -- `gr(B) ∘ A = 1 + N` with `N` raising weights
  set N := grEnd b wt B ∘ₗ (A - grEnd b wt A)
  have hN : RaisesFil (flagWt F) N :=
    (hs.presFil_grEnd B).comp_raisesFil (hs.raisesFil_sub_grEnd hA)
  have hBA' : grEnd b wt B ∘ₗ A = LinearMap.id + N := by
    change _ = _ + grEnd b wt B ∘ₗ (A - grEnd b wt A)
    rw [LinearMap.comp_sub, hgBA]; abel
  have hdetB : LinearMap.det (grEnd b wt B) = 1 := by
    have := congr_arg LinearMap.det hBA'
    rwa [LinearMap.det_comp, det_specP, mul_one,
      LinearMap.det_id_add_of_isNilpotent hN.isNilpotent_flagWt] at this
  have hdetA : LinearMap.det (grEnd b wt A) = 1 := by
    have := congr_arg LinearMap.det hgAB
    rwa [LinearMap.det_comp, hdetB, mul_one, LinearMap.det_id] at this
  obtain ⟨m, hm⟩ :=
    exists_specP_eq_of_det_eq_one hQ hgAB hgBA (hs.bform_grEnd hA (bform_specP p)) hdetA
  have hmB : (specP Q m⁻¹ : V →ₗ[K] V) = grEnd b wt B := by
    have h1 : (specP Q m : V →ₗ[K] V) ∘ₗ (specP Q m⁻¹ : V →ₗ[K] V) = LinearMap.id := by
      ext v; exact specP_inv_apply_apply m v
    calc (specP Q m⁻¹ : V →ₗ[K] V)
        = (grEnd b wt B ∘ₗ grEnd b wt A) ∘ₗ (specP Q m⁻¹ : V →ₗ[K] V) := by rw [hgBA]; rfl
      _ = grEnd b wt B ∘ₗ ((specP Q m : V →ₗ[K] V) ∘ₗ (specP Q m⁻¹ : V →ₗ[K] V)) := by
          rw [hm]; rfl
      _ = grEnd b wt B := by rw [h1]; rfl
  refine ⟨m, m⁻¹ * p, by group,
    fun j => by rw [← LinearEquiv.coe_coe, hm]; exact isHomog_grEnd A j, ?_, ?_⟩
  · have : (specP Q (m⁻¹ * p) : V →ₗ[K] V) = grEnd b wt B ∘ₗ A := by
      rw [← hmB, map_mul]; rfl
    rw [this, hBA', add_sub_cancel_left]
    exact hN
  · -- `P(y⁻¹) − 1 = B ∘ (gr A − A)`
    have : (specP Q (m⁻¹ * p)⁻¹ : V →ₗ[K] V) - LinearMap.id = -(B ∘ₗ (A - grEnd b wt A)) := by
      have h : (specP Q (m⁻¹ * p)⁻¹ : V →ₗ[K] V) = B ∘ₗ grEnd b wt A := by
        rw [mul_inv_rev, inv_inv, map_mul, ← hm]; rfl
      rw [h, LinearMap.comp_sub, hBA]; abel
    rw [this]
    exact fun w v hv => neg_mem (hB.comp_raisesFil (hs.raisesFil_sub_grEnd hA) w v hv)

omit [Invertible (2 : K)] [Fintype ι] in
theorem repr_cochar (τ : K) (x : V) (i : ι) :
    b.repr (cochar b wt τ x) i = τ ^ wt i * b.repr x i := by
  have : (b.coord i) ∘ₗ cochar b wt τ = τ ^ wt i • b.coord i := by
    classical
    refine b.ext fun j => ?_
    rw [LinearMap.comp_apply, cochar_basis, map_smul, LinearMap.smul_apply, Basis.coord_apply,
      b.repr_self, Finsupp.single_apply]
    split_ifs with h <;> simp [h]
  exact congr($this x)

omit [Invertible (2 : K)] [Fintype ι] in
/-- A weight-preserving endomorphism commutes with the cocharacter. -/
theorem cochar_comp_of_isHomog {M : V →ₗ[K] V} (hM : ∀ j, IsHomog b wt (M (b j)) (wt j)) (τ : K) :
    cochar b wt τ ∘ₗ M = M ∘ₗ cochar b wt τ := by
  refine b.ext fun j => b.repr.injective (Finsupp.ext fun i => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, repr_cochar, cochar_basis, map_smul, map_smul,
    Finsupp.smul_apply, smul_eq_mul]
  by_cases h : wt i = wt j
  · rw [h]
  · rw [hM j i h, mul_zero, mul_zero]

omit [Invertible (2 : K)] [Fintype ι] in
/-- An endomorphism commuting with `λ(τ)`, whose powers `τ^w` separate the weights, preserves
the weight of each basis vector. -/
theorem isHomog_of_comp_cochar {τ : K} (hτ : Function.Injective fun w : ℤ => τ ^ w)
    {A : V →ₗ[K] V} (hA : A ∘ₗ cochar b wt τ = cochar b wt τ ∘ₗ A) (j : ι) :
    IsHomog b wt (A (b j)) (wt j) := by
  intro i hi
  have h := congr(b.repr ($hA (b j)) i)
  simp only [LinearMap.comp_apply, cochar_basis, map_smul, repr_cochar,
    Finsupp.smul_apply, smul_eq_mul] at h
  by_contra h0
  exact hi (hτ (mul_right_cancel₀ h0 h).symm)

omit [Fintype ι] in
/-- A lift `m ∈ GSpin(V)` of a weight-preserving isometry commutes with a lift `T` of the
cocharacter up to a central scalar, as `P(m)` commutes with `λ(τ)` and `ker P = G_m`.  (For `m` in
the Levi subgroup the scalar is in fact `1`; the weaker form suffices here.) -/
theorem exists_mul_eq_scalarGSpin_mul_of_isHomog [FiniteDimensional K V] (hQ : IsNondeg Q)
    {τ : K} {T m : GSpin Q}
    (hT : ∀ i, specP Q T (b i) = τ ^ wt i • b i)
    (hm : ∀ j, IsHomog b wt (specP Q m (b j)) (wt j)) :
    ∃ s : Kˣ, T * m = scalarGSpin Q s * (m * T) := by
  have hTc : (specP Q T : V →ₗ[K] V) = cochar b wt τ :=
    b.ext fun i => by rw [cochar_basis]; exact hT i
  have hcomm : specP Q (T * m) = specP Q (m * T) := by
    refine LinearEquiv.toLinearMap_injective ?_
    rw [map_mul, map_mul]
    change (specP Q T : V →ₗ[K] V) ∘ₗ (specP Q m : V →ₗ[K] V) =
      (specP Q m : V →ₗ[K] V) ∘ₗ (specP Q T : V →ₗ[K] V)
    rw [hTc]
    exact cochar_comp_of_isHomog hm τ
  have hk : T * m * (m * T)⁻¹ ∈ (specP Q).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hcomm, mul_inv_cancel]
  rw [ker_specP hQ] at hk
  obtain ⟨s, hs⟩ := hk
  exact ⟨s, by rw [hs, inv_mul_cancel_right]⟩

end Levi

end GSpinGGP
