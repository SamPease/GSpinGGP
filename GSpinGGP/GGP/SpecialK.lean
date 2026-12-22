/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.AnisotropicLattice
import GSpinGGP.Foundations.WittFrame
import GSpinGGP.GGP.SpecialLattice
import GSpinGGP.Literature.SpecialKIwasawa

/-!
# Special maximal compact subgroups in good position, in lattice form

Waldspurger (*Une formule intégrale reliée à la conjecture locale de Gross–Prasad*, Compositio
Math. 146 (2010); "W1", cited with the pagination of arXiv:0902.1875v1) and Beuzart-Plessis
(Astérisque 418, §1.10, §5.2) define `θ_f` with a **special** maximal compact subgroup `K` in good
position relative to a Levi subgroup `M`.  For orthogonal groups W1 describes these subgroups by
lattices (§7.1, arXiv p. 34; §7.2, arXiv pp. 34–35).  This file transcribes that description to
`G = GSpin(W) × GSpin(V)` and a flag Levi datum `L`.

The special lattices of W1 §7.1 (`SpecialLattice`), the condition `SpecialLattice.IsAdapted` and
the stabilizer `GGPData.specialStab` are defined in `GGP/SpecialLattice.lean`, below the
literature axiom `tits_iwasawa_specialStab` (`Literature/SpecialKIwasawa.lean`) that this file
uses.

## The predicate

* `GGPData.GoodK.IsSpecial K`: `K` **equals** `specialStab S_W S_V` (defined in
  `GGP/SpecialLattice.lean`, with `SpecialLattice.IsAdapted`) for special lattices adapted to `L`.

## Identification with "special, in good position relative to `M`"

1. *Special subgroups* are the stabilizers `G(F)^x` of special points `x` of the extended building
   (Tits, *Reductive groups over local fields*, Corvallis (PSPUM 33 Part 1), 3.1, p. 50, with the
   extended apartment of 1.2, pp. 31–32); they are maximal compact (3.2).
2. For `G = GSpin(W) × GSpin(V)` the building is the product of the buildings of the factors and
   special means special in each factor (Tits 2.1, p. 44; 1.9, p. 35; 1.12, p. 38).
3. `GSpin(U)` and `SO(U)` have the same reduced building, that of the adjoint group `PSO(U)`, with
   `GSpin(U)` acting through `P : GSpin(U) → SO(U)` (Bruhat–Tits, *Groupes réductifs sur un corps
   local II*, Publ. IHÉS 60 (1984), 4.2.15; for groups that are not quasi-split, 5.1.20 Remarque 1,
   and 5.1.29 for the extended building), and the same local Dynkin diagram, hence the same special
   points (Tits 1.12).  The stabilizer of `ℐ × {0}` in the extended building is
   `G(F)¹ = {g : ω(χ(g)) = 0 for all χ ∈ X_F(G)}` (BT II 4.2.16), which is `ker H_G` (`hcG`).
   Hence the special subgroups of `GSpin(U)(F)` are the `{g : H(g) = 0, P(g) ∈ K_SO}` for `K_SO`
   special in `SO(U)(F)`.  This is an identification through general Bruhat–Tits theory (stated
   there for all reductive groups), not a statement about `SO` carried over to `GSpin`.
4. For `R` special, the stabilizer of `R` in `SO(U)(F)` is a special compact subgroup (W1 §7.1,
   arXiv p. 34; **stated there without proof**; W1's hypotheses: `F` non-archimedean of
   characteristic `0`, any residue characteristic, `U` any nondegenerate quadratic space).
5. For `R` adapted to `M`, that stabilizer is in good position relative to `M_min = A·SO(V_an)`
   (W1 §7.2, arXiv pp. 34–35, **stated there without proof**).  W1 §7.2 takes `V = W' ⊕ D ⊕ Z`
   with `D` a line and `Z` hyperbolic with basis `v_{±1}, …, v_{±r}`, and `V₀ = W' ⊕ D`.  If
   `V_an ≠ 0`, apply it with `Z` the span of the whole hyperbolic system, `V₀ = V_an` and `D` any
   anisotropic line of `V_an`; then `M_min = A·SO(V_an)`.  If `V_an = 0` and `n ≥ 1`, apply it with
   `Z` spanned by `v_{±1}, …, v_{±(n−1)}` and `V₀` the plane of `v_{±n}`
   (`D = F(v_n + v_{−n})`, `W' = F(v_n − v_{−n})`, both anisotropic); then `M_min = A`, the torus of
   the whole system.  (If `V = 0` there is nothing to prove.)  In both cases good position holds
   relative to every Levi subgroup containing `A`, by W1's definition
   of good position (§1.1: `K` fixes a special point of the apartment of *some* maximal split torus
   of `M`), and `A ⊆ M` (see `IsAdapted`).

So `K.IsSpecial` implies that `K` is special and in good position relative to `M` in the sense of
W1 §1.1 and Beuzart-Plessis §1.10.  The converse (every special `K` in good position relative to
`M` has this form for `L`'s weight bases) is not printed and is not needed: the predicate is
meant to be used in the "for some and for every such `K`" form, where a smaller non-empty class is
harmless.

## Main results

* `GGPData.specialStab_eq_latticeK`: if `R_W`, `R_V` are the coordinate lattices `Λ_{e_W}`,
  `Λ_{e_V}` and neither `W` nor `V` is a hyperbolic plane, `specialStab = latticeK e_W e_V`.
* `GGPData.isOpen_specialStab`, `GGPData.isCompact_specialStab`: for coordinate lattices.
* `GGPData.pair_scalarGSpin_mem_specialStab`: every special stabilizer contains the scalars of
  norm `1` of `GSpin(W)`.
* `GGPData.exists_goodK_eq_specialStab`: the stabilizer of adapted special lattices is a `GoodK`,
  from `SpecialLattice.exists_basis_R_eq` (an adapted special lattice is a coordinate lattice of
  a basis made of vectors of weight spaces) and the literature axiom
  `tits_iwasawa_specialStab` (the Iwasawa decomposition `G = P K` for `P ∈ 𝒫(M)`: Tits,
  Corvallis, 3.3.2 and Waldspurger 2003, p. 240, applied through W1 §7.1–7.2 and the
  identification above).
* `SpecialLattice.exists_isAdapted`: for a nondegenerate form and a basis with weights that is
  `polar`-orthogonal across weights not summing to `0`, an adapted special lattice exists.
* `GGPData.exists_specialK`: every reduced Levi datum has a special `GoodK`, from
  `exists_isAdapted` and `exists_goodK_eq_specialStab` (hence from `tits_iwasawa_specialStab`).
  It is on the path of `local_ggp` (through `thetaF`, `TraceFormula/ThetaFGlobal.lean`), which
  relies on the existence of special presentations.

The checks at `gl2Data` are in `Sanity/GL2SpecialK.lean`: `gl2GoodK` is special; a `GoodK` of
finite index in it is not; the lattice `⟨z₋₁, z₀, ϖ · ½ z₁⟩` (for `ϖ` a uniformizer, that of an
edge midpoint of the tree) is not a special lattice; and the lattice `⟨z₋₁, ϖ z₀, ϖ · ½ z₁⟩`
(stabilizer the normalizer of an Iwahori subgroup: standard for `PGL₂`, not formalized here)
satisfies every condition except `attained` and is excluded by `attained`
(`not_exists_specialLattice_R_eq_iwahori`).
-/

noncomputable section

open Module

namespace GSpinGGP

section SpecialLattice

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
  {V : Type*} [AddCommGroup V] [Module F V]


omit [PAdicField F] in
/-- The `polar`-pairing of `Σ aᵢ vᵢ + Σ bᵢ v'ᵢ + y` (`y ∈ V_an`) with `v'_k` is `a_k`. -/
theorem SpecialLattice.polar_sum_v' {Q : QuadraticForm F V} (S : SpecialLattice Q)
    (a b : Fin S.n → F) {y : V} (hy : y ∈ S.Van) (k : Fin S.n) :
    QuadraticMap.polar Q (∑ i, a i • S.v i + ∑ i, b i • S.v' i + y) (S.v' k) = a k := by
  have hyk : QuadraticMap.polar Q y (S.v' k) = 0 := by
    rw [QuadraticMap.polar_comm]; exact ((mem_hypOrth.1 hy) k).2
  rw [← QuadraticMap.polarBilin_apply_apply] at hyk ⊢
  simp [map_sum, LinearMap.sum_apply, QuadraticMap.polarBilin_apply_apply, S.polar_v_v',
    S.polar_v'_v', hyk]

omit [PAdicField F] in
/-- The `polar`-pairing of `Σ aᵢ vᵢ + Σ bᵢ v'ᵢ + y` (`y ∈ V_an`) with `v_k` is `b_k`. -/
theorem SpecialLattice.polar_sum_v {Q : QuadraticForm F V} (S : SpecialLattice Q)
    (a b : Fin S.n → F) {y : V} (hy : y ∈ S.Van) (k : Fin S.n) :
    QuadraticMap.polar Q (∑ i, a i • S.v i + ∑ i, b i • S.v' i + y) (S.v k) = b k := by
  have hyk : QuadraticMap.polar Q y (S.v k) = 0 := by
    rw [QuadraticMap.polar_comm]; exact ((mem_hypOrth.1 hy) k).1
  rw [← QuadraticMap.polarBilin_apply_apply] at hyk ⊢
  simp [map_sum, LinearMap.sum_apply, QuadraticMap.polarBilin_apply_apply, S.polar_v_v,
    S.polar_v'_v, hyk]

/-- **A special lattice adapted to `(b, wt)` is a coordinate lattice `Λ_e` for a basis `e` made of
vectors of weight spaces.**

This is W1 §7.1's "C'est un `𝒪_F`-réseau de `V_an`" (stated there without proof) together with the
splitting `V = Z ⊕ V_an`.  `V = Z ⊕ V_an` through `x ↦ (polar(x, v'_k), polar(x, v_k), x − Σ …)`
(`sub_sum_mem_Van`, `polar_sum_v'`, `polar_sum_v`).  For `Q` anisotropic on `V_an`,
`R_an = {y ∈ V_an : ‖Q y‖ ≤ r}` is the coordinate lattice of a basis `f_j` of `V_an`
(`QuadraticMap.Anisotropic.exists_basis_setOf_norm_apply_le`; O'Meara, *Introduction to quadratic
forms*, 91:1), in every residue characteristic.  Take `e = (v_i, a • v'_i, f_j)` with `‖a‖ = r`;
the `v_i`, `v'_i` lie in weight spaces and `f_j ∈ V_an ⊆ wtSpan 0` by `IsAdapted`. -/
theorem SpecialLattice.exists_basis_R_eq [Module.Finite F V] {Q : QuadraticForm F V}
    (S : SpecialLattice Q) {ι : Type*} {b : Basis ι F V} {wt : ι → ℤ} (hS : S.IsAdapted b wt) :
    ∃ (k : ℕ) (e : Basis (Fin k) F V), (∀ i, ∃ w, e i ∈ wtSpan b wt w) ∧
      S.R = {x | ∀ i, ‖e.repr x i‖ ≤ 1} := by
  classical
  obtain ⟨a, ha0, har⟩ := S.exists_norm_eq
  have hr : 0 < S.r := har ▸ norm_pos_iff.2 ha0
  -- `R_an` is a coordinate lattice of `V_an`.
  have hQan : (Q.comp S.Van.subtype).Anisotropic := fun y hy =>
    Subtype.ext (S.aniso y y.2 hy)
  obtain ⟨m, f, hf⟩ := hQan.exists_basis_setOf_norm_apply_le hr
  have hf' : ∀ y : S.Van, ‖Q y‖ ≤ S.r ↔ ∀ j, ‖f.repr y j‖ ≤ 1 := fun y =>
    Set.ext_iff.1 hf y
  -- The splitting `V = Z ⊕ V_an` as a linear equivalence.
  let frame : V →ₗ[F] V :=
    ∑ k, ((QuadraticMap.polarBilin Q).flip (S.v' k)).smulRight (S.v k) +
      ∑ k, ((QuadraticMap.polarBilin Q).flip (S.v k)).smulRight (S.v' k)
  have hframe : ∀ x, frame x = ∑ k, QuadraticMap.polar Q x (S.v' k) • S.v k +
      ∑ k, QuadraticMap.polar Q x (S.v k) • S.v' k := fun x => by
    simp only [frame, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.flip_apply, QuadraticMap.polarBilin_apply_apply]
  let proj : V →ₗ[F] S.Van := (LinearMap.id - frame).codRestrict S.Van fun x => by
    simpa [hframe] using S.sub_sum_mem_Van x
  let φ : V →ₗ[F] ((Fin S.n → F) × (Fin S.n → F)) × S.Van :=
    ((LinearMap.pi fun k => (QuadraticMap.polarBilin Q).flip (S.v' k)).prod
      (a⁻¹ • LinearMap.pi fun k => (QuadraticMap.polarBilin Q).flip (S.v k))).prod proj
  let ψ : ((Fin S.n → F) × (Fin S.n → F)) × S.Van →ₗ[F] V :=
    Fintype.linearCombination F S.v ∘ₗ (LinearMap.fst F _ _ ∘ₗ LinearMap.fst F _ _) +
      a • (Fintype.linearCombination F S.v' ∘ₗ (LinearMap.snd F _ _ ∘ₗ LinearMap.fst F _ _)) +
      S.Van.subtype ∘ₗ LinearMap.snd F _ _
  have hψ : ∀ c d (y : S.Van), ψ ((c, d), y) =
      ∑ i, c i • S.v i + ∑ i, (a * d i) • S.v' i + y := fun c d y => by
    simp [ψ, Fintype.linearCombination_apply, Finset.smul_sum, smul_smul]
  have hφ : ∀ x, φ x = ((fun k => QuadraticMap.polar Q x (S.v' k),
      fun k => a⁻¹ * QuadraticMap.polar Q x (S.v k)), proj x) := fun x => by
    refine Prod.ext (Prod.ext (funext fun k => ?_) (funext fun k => ?_)) rfl <;>
      simp [φ, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm Q _ x]
  have hproj : ∀ x, (proj x : V) = x - frame x := fun x => rfl
  have hψφ : ∀ x, ψ (φ x) = x := fun x => by
    rw [hφ, hψ, hproj, hframe]
    simp only [← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
    abel
  have hφψ : ∀ c d (y : S.Van), φ (ψ ((c, d), y)) = ((c, d), y) := fun c d y => by
    rw [hψ, hφ]
    have h1 := S.polar_sum_v' c (fun i => a * d i) y.2
    have h2 := S.polar_sum_v c (fun i => a * d i) y.2
    refine Prod.ext (Prod.ext (funext h1) (funext fun k => ?_)) (Subtype.ext ?_)
    · simp only [h2, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
    · rw [hproj, hframe]
      simp only [h1, h2]
      abel
  let eqv : V ≃ₗ[F] ((Fin S.n → F) × (Fin S.n → F)) × S.Van :=
    LinearEquiv.ofLinearMap φ ψ (LinearMap.ext fun ⟨⟨c, d⟩, y⟩ => hφψ c d y)
      (LinearMap.ext hψφ)
  let B := ((Pi.basisFun F (Fin S.n)).prod (Pi.basisFun F (Fin S.n))).prod f
  let e₀ := B.map eqv.symm
  have he₀ : ∀ x i, e₀.repr x i = B.repr (φ x) i := fun x i => rfl
  have hb : ∀ i, e₀ i = ψ (((B i).1.1, (B i).1.2), (B i).2) := fun i => rfl
  let σ := Fintype.equivFin ((Fin S.n ⊕ Fin S.n) ⊕ Fin m)
  refine ⟨_, e₀.reindex σ, fun i => ?_, ?_⟩
  · -- the basis vectors lie in weight spaces
    rw [Basis.reindex_apply]
    rcases σ.symm i with (k | k) | j
    · obtain ⟨w, hw⟩ := hS.1 k
      refine ⟨w, ?_⟩
      have : e₀ (Sum.inl (Sum.inl k)) = S.v k := by
        rw [hb, hψ]
        simp [B, Pi.single_apply]
      rw [this]; exact hw
    · obtain ⟨w, hw⟩ := hS.2.1 k
      refine ⟨w, ?_⟩
      have : e₀ (Sum.inl (Sum.inr k)) = a • S.v' k := by
        rw [hb, hψ]
        simp [B, Pi.single_apply]
      rw [this]; exact Submodule.smul_mem _ _ hw
    · refine ⟨0, ?_⟩
      have : e₀ (Sum.inr j) = f j := by
        rw [hb, hψ]
        simp [B]
      rw [this]; exact hS.2.2 (f j).2
  · -- the lattice
    ext x
    simp only [Set.mem_ofPred_eq, Basis.repr_reindex_apply]
    rw [← σ.symm.surjective.forall (p := fun j => ‖e₀.repr x j‖ ≤ 1)]
    simp only [Sum.forall, he₀, B, Basis.prod_repr_inl, Basis.prod_repr_inr, Pi.basisFun_repr, hφ]
    constructor
    · rintro ⟨c, d, y, hc, hd, hy, hQy, rfl⟩
      have h1 := S.polar_sum_v' c d hy
      have h2 := S.polar_sum_v c d hy
      have hpy : proj (∑ i, c i • S.v i + ∑ i, d i • S.v' i + y) = ⟨y, hy⟩ := by
        apply Subtype.ext
        rw [hproj, hframe]
        simp only [h1, h2]
        abel
      refine ⟨⟨fun k => by rw [h1]; exact hc k, fun k => ?_⟩, fun j => ?_⟩
      · rw [h2, norm_mul, norm_inv, har, inv_mul_le_iff₀ hr, mul_one]
        exact hd k
      · rw [hpy]
        exact (hf' ⟨y, hy⟩).1 hQy j
    · rintro ⟨⟨hc, hd⟩, hy⟩
      refine ⟨fun k => QuadraticMap.polar Q x (S.v' k), fun k => QuadraticMap.polar Q x (S.v k),
        proj x, hc, fun k => ?_, (proj x).2, (hf' (proj x)).2 hy, ?_⟩
      · have := hd k
        rwa [norm_mul, norm_inv, har, inv_mul_le_iff₀ hr, mul_one] at this
      · rw [hproj, hframe]
        abel

/-- **Adapted special lattices exist**: for a nondegenerate `Q` and a basis `b` with weights `wt`
such that `bform Q (b i) (b j) = 0` unless `wt i + wt j = 0` (the orthogonality of a flag
splitting, `IsFlagSplitting.orth`), there is a special lattice adapted to `(b, wt)`.

The hyperbolic system is `v = (b_i)_{wt i > 0} ⊔ (e_j)`, `v' = (b*_i)_{wt i > 0} ⊔ (f_j)`, where
`b*` is the `polar`-dual basis of `b` (`b*_i` lies in the weight-`(−wt i)` space: its component off
that space is `polar`-orthogonal to every `b_m`) and `(e_j, f_j)` is a hyperbolic system of the
weight-`0` space `X_0` (nondegenerate) with anisotropic orthogonal in `X_0`
(`QuadraticForm.exists_hypSystem_anisotropic`).  The orthogonal of the whole system lies in `X_0`
(its coordinates `polar(b*_m, x)` off weight `0` vanish), hence is that anisotropic orthogonal.
Then `r = ‖Q y‖` for any nonzero `y` in it (`attained`), or `r = 1` if it is `0`. -/
theorem SpecialLattice.exists_isAdapted [Module.Finite F V] {Q : QuadraticForm F V}
    (hQ : IsNondeg Q) {ι : Type*} [Fintype ι] (b : Basis ι F V) (wt : ι → ℤ)
    (horth : ∀ i j, wt i + wt j ≠ 0 → bform Q (b i) (b j) = 0) :
    ∃ S : SpecialLattice Q, S.IsAdapted b wt := by
  classical
  have hpo : ∀ i j, wt i + wt j ≠ 0 → QuadraticMap.polar Q (b i) (b j) = 0 := fun i j h => by
    rw [polar_eq_two_mul_bform, horth i j h, mul_zero]
  have hmem : ∀ i w, wt i = w → b i ∈ wtSpan b wt w := fun i w h =>
    Submodule.subset_span ⟨i, h, rfl⟩
  -- weight spaces are `polar`-orthogonal unless the weights sum to `0`
  have hspan : ∀ {w w' : ℤ} {x y : V}, x ∈ wtSpan b wt w → y ∈ wtSpan b wt w' → w + w' ≠ 0 →
      QuadraticMap.polar Q x y = 0 := by
    intro w w' x y hx hy hww
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, hj, rfl⟩ := hy
        exact hpo i j (by simp only [Set.mem_ofPred_eq] at hi hj; omega)
      | zero => simp
      | add y z _ _ hy hz => rw [QuadraticMap.polar_add_right, hy, hz, add_zero]
      | smul c y _ hy => rw [QuadraticMap.polar_smul_right, hy, smul_zero]
    | zero => simp
    | add x z _ _ hx hz => rw [QuadraticMap.polar_add_left, hx, hz, add_zero]
    | smul c x _ hx => rw [QuadraticMap.polar_smul_left, hx, smul_zero]
  -- the dual basis of `b` for `polar`
  have hnd : (QuadraticMap.polarBilin Q).Nondegenerate :=
    QuadraticMap.nondegenerate_polar_iff.2 ((isNondeg_iff_nondegenerate Q).1 hQ)
  let D := LinearMap.BilinForm.dualBasis (QuadraticMap.polarBilin Q) hnd b
  have hDb : ∀ i j, QuadraticMap.polar Q (D i) (b j) = if j = i then 1 else 0 := fun i j =>
    LinearMap.BilinForm.apply_dualBasis_left hnd b i j
  have hbrepr : ∀ x j, b.repr x j = QuadraticMap.polar Q (D j) x := fun x j => by
    have : b.coord j = QuadraticMap.polarBilin Q (D j) := b.ext fun k => by
      rw [Basis.coord_apply, Basis.repr_self, QuadraticMap.polarBilin_apply_apply, hDb,
        Finsupp.single_apply]
      by_cases h : k = j
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [← Basis.coord_apply, this, QuadraticMap.polarBilin_apply_apply]
  have hzero : ∀ z, (∀ m, QuadraticMap.polar Q z (b m) = 0) → z = 0 := fun z h =>
    D.ext_elem fun m => by
      rw [LinearMap.BilinForm.dualBasis_repr_apply, QuadraticMap.polarBilin_apply_apply, h,
        map_zero, Finsupp.zero_apply]
  -- a criterion for lying in a weight space
  have hcrit : ∀ x w, (∀ m, wt m + w ≠ 0 → QuadraticMap.polar Q x (b m) = 0) →
      x ∈ wtSpan b wt w := by
    intro x w hx
    set y := ∑ k ∈ Finset.univ.filter (fun k => wt k = w), b.repr x k • b k with hy_def
    set z := ∑ k ∈ Finset.univ.filter (fun k => ¬ wt k = w), b.repr x k • b k with hz_def
    have hxyz : x = y + z := by
      rw [hy_def, hz_def, Finset.sum_filter_add_sum_filter_not]
      exact (b.sum_repr x).symm
    have hy : y ∈ wtSpan b wt w :=
      sum_mem fun k hk => Submodule.smul_mem _ _ (hmem k w (Finset.mem_filter.1 hk).2)
    have hz : z = 0 := hzero z fun m => by
      by_cases hm : wt m + w = 0
      · have : QuadraticMap.polar Q z (b m) =
            ∑ k ∈ Finset.univ.filter (fun k => ¬ wt k = w),
              b.repr x k * QuadraticMap.polar Q (b k) (b m) := by
          rw [hz_def, ← QuadraticMap.polarBilin_apply_apply, map_sum, LinearMap.sum_apply]
          simp [QuadraticMap.polarBilin_apply_apply]
        rw [this]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [hpo k m (by have := (Finset.mem_filter.1 hk).2; omega), mul_zero]
      · have h1 := hx m hm
        rw [hxyz, QuadraticMap.polar_add_left, hspan hy (hmem m _ rfl) (by omega), zero_add] at h1
        exact h1
    rw [hxyz, hz, add_zero]
    exact hy
  have hD : ∀ i, D i ∈ wtSpan b wt (-wt i) := fun i => hcrit _ _ fun m hm => by
    rw [hDb, ite_eq_right_iff]
    rintro rfl
    omega
  -- the weight-`0` space is nondegenerate
  set X₀ := wtSpan b wt 0
  have hrad : (Q.restrict X₀).radical = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    rw [QuadraticMap.mem_radical_iff'] at hw
    have hw0 : Q w = 0 := hw.1
    have hpw : ∀ u : X₀, QuadraticMap.polar Q w u = 0 := fun u => by
      have h := hw.2 u
      simp only [QuadraticMap.restrict_apply, Submodule.coe_add] at h
      rw [QuadraticMap.polar, h, hw0]
      ring
    refine Subtype.ext (hzero _ fun m => ?_)
    by_cases hm : wt m = 0
    · exact hpw ⟨b m, hmem m 0 hm⟩
    · exact hspan w.2 (hmem m _ rfl) (by omega)
  obtain ⟨p, e, f, -, hee, hff, hef, hW⟩ := QuadraticForm.exists_hypSystem_anisotropic _ hrad
  have hpX : ∀ a c : X₀, QuadraticMap.polar (Q.restrict X₀) a c = QuadraticMap.polar Q a c :=
    fun _ _ => rfl
  -- the hyperbolic system
  let P := {i : ι // 0 < wt i}
  let σ : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let v : Fin (Fintype.card P + p) → V := Fin.append (fun k => b (σ k)) (fun j => (e j : V))
  let v' : Fin (Fintype.card P + p) → V := Fin.append (fun k => D (σ k)) (fun j => (f j : V))
  have hσ : ∀ k, 0 < wt (σ k : ι) := fun k => (σ k).2
  have hbX : ∀ k, b (σ k) ∈ wtSpan b wt (wt (σ k : ι)) := fun k => hmem _ _ rfl
  have hv_v' : ∀ i j, QuadraticMap.polar Q (v i) (v' j) = if i = j then 1 else 0 := by
    intro i j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;>
      simp only [v, v', Fin.append_left, Fin.append_right]
    · rw [QuadraticMap.polar_comm, hDb]
      simp only [Subtype.coe_inj, σ.injective.eq_iff, Fin.castAdd_inj]
    · rw [hspan (hbX k) (f l).2 (by have := hσ k; omega)]
      simp
    · rw [hspan (e k).2 (hD _) (by have := hσ l; omega)]
      simp
    · rw [← hpX, hef]
      simp
  have hv_v : ∀ i j, QuadraticMap.polar Q (v i) (v j) = 0 := by
    intro i j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;>
      simp only [v, Fin.append_left, Fin.append_right]
    · exact hspan (hbX k) (hbX l) (by have := hσ k; have := hσ l; omega)
    · exact hspan (hbX k) (e l).2 (by have := hσ k; omega)
    · exact hspan (e k).2 (hbX l) (by have := hσ l; omega)
    · rw [← hpX, hee]
  have hv'_v' : ∀ i j, QuadraticMap.polar Q (v' i) (v' j) = 0 := by
    intro i j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;>
      simp only [v', Fin.append_left, Fin.append_right]
    · exact hspan (hD _) (hD _) (by have := hσ k; have := hσ l; omega)
    · exact hspan (hD _) (f l).2 (by have := hσ k; omega)
    · exact hspan (f k).2 (hD _) (by have := hσ l; omega)
    · rw [← hpX, hff]
  -- the orthogonal of the system lies in `X₀`
  have hVan : ∀ x ∈ hypOrth Q v v', x ∈ X₀ := by
    intro x hx
    rw [mem_hypOrth] at hx
    have hpos : ∀ {w : ℤ} {y : V}, 0 < w → y ∈ wtSpan b wt w → QuadraticMap.polar Q y x = 0 := by
      intro w y hw hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨k, hk, rfl⟩ := hy
        have hk' : 0 < wt k := by simp only [Set.mem_ofPred_eq] at hk; omega
        have := (hx (Fin.castAdd p (σ.symm ⟨k, hk'⟩))).1
        simpa [v, Fin.append_left] using this
      | zero => simp
      | add y z _ _ hy hz => rw [QuadraticMap.polar_add_left, hy, hz, add_zero]
      | smul c y _ hy => rw [QuadraticMap.polar_smul_left, hy, smul_zero]
    change x ∈ Submodule.span F (b '' {j | wt j = 0})
    rw [Basis.mem_span_image]
    intro m hm
    by_contra hne
    apply Finsupp.mem_support_iff.1 hm
    rw [hbrepr]
    rcases lt_or_gt_of_ne (show wt m ≠ 0 from hne) with hneg | hpos'
    · exact hpos (by omega) (hD m)
    · have := (hx (Fin.castAdd p (σ.symm ⟨m, hpos'⟩))).2
      simpa [v', Fin.append_left] using this
  have haniso : ∀ x ∈ hypOrth Q v v', Q x = 0 → x = 0 := by
    intro x hx hQx
    have hx0 := hVan x hx
    rw [mem_hypOrth] at hx
    have := hW ⟨x, hx0⟩ (fun j => by
      have h := hx (Fin.natAdd (Fintype.card P) j)
      simp only [v, v', Fin.append_right] at h
      rw [hpX, hpX, QuadraticMap.polar_comm, h.1, QuadraticMap.polar_comm, h.2]
      exact ⟨rfl, rfl⟩) hQx
    simpa using congrArg Subtype.val this
  -- the scale `r`
  obtain ⟨r, hr, hatt⟩ : ∃ r : ℝ, (∃ a : F, a ≠ 0 ∧ ‖a‖ = r) ∧
      (hypOrth Q v v' ≠ ⊥ → ∃ y ∈ hypOrth Q v v', ‖Q y‖ = r) := by
    by_cases hbot : hypOrth Q v v' = ⊥
    · exact ⟨1, ⟨1, one_ne_zero, norm_one⟩, fun h => absurd hbot h⟩
    · obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      exact ⟨‖Q y‖, ⟨Q y, fun h => hy0 (haniso y hy h), rfl⟩, fun _ => ⟨y, hy, rfl⟩⟩
  refine ⟨⟨Fintype.card P + p, v, v', hv_v', hv_v, hv'_v', haniso, r, hr, hatt⟩, ?_, ?_, hVan⟩
  · intro i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · exact ⟨_, by simpa [v, Fin.append_left] using hbX k⟩
    · exact ⟨0, by simp [v, Fin.append_right]⟩
  · intro i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · exact ⟨_, by simpa [v', Fin.append_left] using hD (σ k : ι)⟩
    · exact ⟨0, by simp [v', Fin.append_right]⟩

/-- **The stabilizer of `Λ_e` with `H = 0` is compact**, given that `latticeSpin Q e` is: off a
hyperbolic plane the two groups are equal (`H = 0` is `‖detChar‖ = 1`); on a hyperbolic plane
`GSpin` is its own split centre and `ker H` is compact
(`isCompact_splitCentral_inter_ker_hcMap`). -/
theorem isCompact_latticeStab_inf_ker_hcMap [Module.Finite F V] {κ : Type*} [Finite κ]
    [TopologicalSpace V] [IsModuleTopology F V] (Q : QuadraticForm F V) (e : Basis κ F V)
    (hK : IsCompact (latticeSpin Q e : Set (GSpin Q))) :
    IsCompact ((latticeStab Q {x | ∀ i, ‖e.repr x i‖ ≤ 1} ⊓ (hcMap Q).ker : Subgroup (GSpin Q)) :
      Set (GSpin Q)) := by
  classical
  by_cases hQ : IsHypPlane Q
  · have hopen : IsOpen ((latticeStab Q {x | ∀ i, ‖e.repr x i‖ ≤ 1} ⊓ (hcMap Q).ker :
        Subgroup (GSpin Q)) : Set (GSpin Q)) := by
      refine Subgroup.isOpen_mono (H₁ := latticeSpin Q e ⊓ (hcMap Q).ker) ?_ ?_
      · exact fun k hk => ⟨(mem_latticeSpin_iff_mem_latticeStab.1 hk.1).1, hk.2⟩
      · exact (isClopen_latticeSpin Q e).isOpen.inter ((isLocallyConstant_hcMap Q).isOpen_fiber 1)
    refine (isCompact_splitCentral_inter_ker_hcMap Q).of_isClosed_subset
      (Subgroup.isClosed_of_isOpen _ hopen) fun k hk => ⟨by simp [splitCentralGSpin, hQ], hk.2⟩
  · convert hK using 2
    ext k
    simp only [Subgroup.mem_inf, MonoidHom.mem_ker, mem_latticeSpin_iff_mem_latticeStab,
      hcMap_eq_one_iff_of_not_isHypPlane hQ]

end SpecialLattice

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- **`specialStab` of coordinate lattices is `latticeK`** when neither `W` nor `V` is a
hyperbolic plane: then `H_G(g) = 0` is `‖detChar‖ = 1` on both factors. -/
theorem specialStab_eq_latticeK {nW nV : ℕ} (eW : Basis (Fin nW) F (Fin d.m → F))
    (eV : Basis (Fin nV) F d.V) (SW : SpecialLattice d.QW) (SV : SpecialLattice d.QV)
    (hRW : SW.R = {x | ∀ i, ‖eW.repr x i‖ ≤ 1}) (hRV : SV.R = {x | ∀ i, ‖eV.repr x i‖ ≤ 1})
    (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV) :
    d.specialStab SW SV = d.latticeK eW eV := by
  ext g
  rw [mem_specialStab, hcG_eq_one_iff, hcMap_eq_one_iff_of_not_isHypPlane hW,
    hcMap_eq_one_iff_of_not_isHypPlane hV, hRW, hRV, mem_latticeStab_coord, mem_latticeStab_coord]
  simp only [latticeK, Subgroup.mem_inf, Subgroup.mem_comap, latticeSpin, Subgroup.mem_mk,
    Submonoid.mem_mk, Subsemigroup.mem_mk]
  change _ ↔ (_ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _)
  tauto

/-- **Every special stabilizer contains the scalars of norm one of `GSpin(W)`**: they act
trivially on `W` and have `H_G = 0`. -/
theorem pair_scalarGSpin_mem_specialStab (SW : SpecialLattice d.QW) (SV : SpecialLattice d.QV)
    {u : Fˣ} (hu : ‖(u : F)‖ = 1) : d.pair (scalarGSpin d.QW u, 1) ∈ d.specialStab SW SV := by
  rw [mem_specialStab, hcG_eq_one_iff, fst_pair, snd_pair]
  refine ⟨⟨hcMap_scalarGSpin_eq_one d.QW hu, map_one _⟩, ⟨?_, ?_⟩, one_mem _⟩
  · intro x hx; rw [specP_scalarGSpin_eq_one]; exact hx
  · intro x hx; rw [← map_inv, specP_scalarGSpin_eq_one]; exact hx

variable {d}

/-- **`K` is special maximal compact, in good position relative to `M`**, in W1's lattice form
(Waldspurger 2010, §7.1–7.2, arXiv pp. 34–35): `K` *equals* the stabilizer `specialStab S_W S_V`
of special lattices `R_W`, `R_V` of `W` and `V` adapted to the weight bases of `L`
(`SpecialLattice.IsAdapted`), i.e.
`K = {g : H_G(g) = 0, P(g) R_W = R_W, P(g) R_V = R_V}`.

Sources and identification steps (written out in the module docstring):
* special subgroups are stabilizers of special points of the extended building, and are maximal
  compact (Tits, Corvallis, 3.1, 1.2, 3.2);
* product: special in `G` is special in each factor (Tits 2.1, 1.9, 1.12);
* `GSpin(U)` versus `SO(U)`: same reduced building and special points, `G(F)¹ = ker H_G`
  (Bruhat–Tits II, 4.2.15–16, 5.1.20 Remarque 1 for non-quasi-split `U`, 5.1.29; Tits 1.12): an
  identification through general Bruhat–Tits theory;
* the stabilizer in `SO(U)(F)` of a special lattice is special (W1 §7.1, **stated without proof**
  there; any residue characteristic);
* for adapted lattices it is in good position relative to `A·SO(U_an)`, hence relative to `M ⊇ A`
  (W1 §7.2, **stated without proof** there; W1 §1.1 for the definition).

Only "lattice form ⇒ special in good position" is used; the converse is neither printed nor
needed.  Checks: `gl2GoodK` is special, and a smaller `GoodK` is not
(`Sanity/GL2SpecialK.lean`). -/
def GoodK.IsSpecial {L : d.FlagLeviDatum} (K : d.GoodK L) : Prop :=
  ∃ (SW : SpecialLattice d.QW) (SV : SpecialLattice d.QV),
    SW.IsAdapted L.bW L.wtW ∧ SV.IsAdapted L.bV L.wtV ∧ K.K = d.specialStab SW SV

/-- A special `K` lies in `ker H_G`. -/
theorem GoodK.IsSpecial.le_ker_hcG {L : d.FlagLeviDatum} {K : d.GoodK L} (hK : K.IsSpecial) :
    K.K ≤ d.hcG.ker := by
  obtain ⟨SW, SV, -, -, hK⟩ := hK
  rw [hK]
  exact fun g hg => (d.mem_specialStab.1 hg).1

/-- A special `K` contains the scalars of norm one of `GSpin(W)`. -/
theorem GoodK.IsSpecial.pair_scalarGSpin_mem {L : d.FlagLeviDatum} {K : d.GoodK L}
    (hK : K.IsSpecial) {u : Fˣ} (hu : ‖(u : F)‖ = 1) : d.pair (scalarGSpin d.QW u, 1) ∈ K.K := by
  obtain ⟨SW, SV, -, -, hK⟩ := hK
  rw [hK]
  exact d.pair_scalarGSpin_mem_specialStab SW SV hu

/-- **`latticeSpin` of `W` is compact**: it is the image of `latticeK` under `g ↦ g_W`. -/
theorem isCompact_latticeSpin_W {nW : ℕ} (eW : Basis (Fin nW) F (Fin d.m → F)) :
    IsCompact (latticeSpin d.QW eW : Set (GSpin d.QW)) := by
  have h := (d.isCompact_latticeK eW (Module.finBasis F d.V)).image d.continuous_fst
  convert h using 1
  ext k
  refine ⟨fun hk => ⟨d.pair (k, 1),
    ⟨show d.fst (d.pair (k, 1)) ∈ latticeSpin _ _ by rw [d.fst_pair]; exact hk,
      show d.snd (d.pair (k, 1)) ∈ latticeSpin _ _ by rw [d.snd_pair]; exact one_mem _⟩,
    d.fst_pair _⟩, ?_⟩
  rintro ⟨g, hg, rfl⟩
  exact hg.1

/-- **`latticeSpin` of `V` is compact**: it is the image of `latticeK` under `g ↦ g_V`. -/
theorem isCompact_latticeSpin_V {nV : ℕ} (eV : Basis (Fin nV) F d.V) :
    IsCompact (latticeSpin d.QV eV : Set (GSpin d.QV)) := by
  have h := (d.isCompact_latticeK (Module.finBasis F (Fin d.m → F)) eV).image d.continuous_snd
  convert h using 1
  ext k
  refine ⟨fun hk => ⟨d.inr k, d.inr_mem_latticeK _ _ hk, d.snd_inr _⟩, ?_⟩
  rintro ⟨g, hg, rfl⟩
  exact hg.2

/-- **`specialStab` of coordinate lattices is open**: it contains the open subgroup
`latticeK ∩ ker H_G`. -/
theorem isOpen_specialStab {nW nV : ℕ} (eW : Basis (Fin nW) F (Fin d.m → F))
    (eV : Basis (Fin nV) F d.V) (SW : SpecialLattice d.QW) (SV : SpecialLattice d.QV)
    (hRW : SW.R = {x | ∀ i, ‖eW.repr x i‖ ≤ 1}) (hRV : SV.R = {x | ∀ i, ‖eV.repr x i‖ ≤ 1}) :
    IsOpen (d.specialStab SW SV : Set ↥d.G) := by
  refine Subgroup.isOpen_mono (H₁ := d.latticeK eW eV ⊓ d.hcG.ker) (fun g hg => ?_)
    ((d.isOpen_latticeK eW eV).inter (d.isLocallyConstant_hcG.isOpen_fiber 1))
  rw [mem_specialStab, hRW, hRV]
  exact ⟨hg.2, (mem_latticeSpin_iff_mem_latticeStab.1 hg.1.1).1,
    (mem_latticeSpin_iff_mem_latticeStab.1 hg.1.2).1⟩

/-- **`specialStab` of coordinate lattices is compact**: it lies in the image under `pair` of the
product of the compact factor sets `latticeStab ∩ ker H` (`isCompact_latticeStab_inf_ker_hcMap`),
and it is closed (open subgroup). -/
theorem isCompact_specialStab {nW nV : ℕ} (eW : Basis (Fin nW) F (Fin d.m → F))
    (eV : Basis (Fin nV) F d.V) (SW : SpecialLattice d.QW) (SV : SpecialLattice d.QV)
    (hRW : SW.R = {x | ∀ i, ‖eW.repr x i‖ ≤ 1}) (hRV : SV.R = {x | ∀ i, ‖eV.repr x i‖ ≤ 1}) :
    IsCompact (d.specialStab SW SV : Set ↥d.G) := by
  have hc := ((isCompact_latticeStab_inf_ker_hcMap d.QW eW (d.isCompact_latticeSpin_W eW)).prod
    (isCompact_latticeStab_inf_ker_hcMap d.QV eV (d.isCompact_latticeSpin_V eV))).image
      d.continuous_pair
  refine hc.of_isClosed_subset (Subgroup.isClosed_of_isOpen _
    (d.isOpen_specialStab eW eV SW SV hRW hRV)) fun g hg => ?_
  rw [SetLike.mem_coe, mem_specialStab, hcG_eq_one_iff, hRW, hRV] at hg
  exact ⟨(d.fst g, d.snd g), ⟨⟨hg.2.1, hg.1.1⟩, ⟨hg.2.2, hg.1.2⟩⟩, d.pair_fst_snd g⟩

/-- **The stabilizer of adapted special lattices is a `GoodK`.**  `R_W`, `R_V` are coordinate
lattices of bases made of vectors of weight spaces (`SpecialLattice.exists_basis_R_eq`); hence
`specialStab` is open and compact (`isOpen_specialStab`, `isCompact_specialStab`) and in good
position; `G = P K` is the literature axiom `tits_iwasawa_specialStab`. -/
theorem exists_goodK_eq_specialStab (L : d.FlagLeviDatum) (SW : SpecialLattice d.QW)
    (SV : SpecialLattice d.QV) (hW : SW.IsAdapted L.bW L.wtW) (hV : SV.IsAdapted L.bV L.wtV) :
    ∃ K : d.GoodK L, K.K = d.specialStab SW SV := by
  obtain ⟨nW, eW, heW, hRW⟩ := SW.exists_basis_R_eq hW
  obtain ⟨nV, eV, heV, hRV⟩ := SV.exists_basis_R_eq hV
  refine ⟨{ K := d.specialStab SW SV
            isOpen := d.isOpen_specialStab eW eV SW SV hRW hRV
            isCompact := d.isCompact_specialStab eW eV SW SV hRW hRV
            mul_eq := tits_iwasawa_specialStab d L SW SV hW hV
            goodPositionW := ⟨Fin nW, inferInstance, eW, heW, ?_⟩
            goodPositionV := ⟨Fin nV, inferInstance, eV, heV, ?_⟩ }, rfl⟩
  · rintro _ ⟨g, hg, rfl⟩
    have h := (d.mem_specialStab.1 hg).2.1
    rw [hRW, mem_latticeStab_coord] at h
    exact h.1
  · rintro _ ⟨g, hg, rfl⟩
    have h := (d.mem_specialStab.1 hg).2.2
    rw [hRV, mem_latticeStab_coord] at h
    exact h.1

/-- **Every reduced Levi datum has a special `GoodK`.**  By `exists_goodK_eq_specialStab` it
suffices to find special lattices of `W` and `V` adapted to the weight bases of `L`; they exist by
`SpecialLattice.exists_isAdapted`, as the splittings are orthogonal across weights not summing to
`0` (`IsFlagSplitting.orth`). -/
theorem exists_specialK (L : d.ReducedLeviDatum) :
    ∃ K : d.GoodK L.toFlagLeviDatum, K.IsSpecial := by
  obtain ⟨SW, hSW⟩ := SpecialLattice.exists_isAdapted d.nondeg L.bW L.wtW L.hsW.orth
  obtain ⟨SV, hSV⟩ := SpecialLattice.exists_isAdapted d.nondeg_QV L.bV L.wtV L.hsV.orth
  obtain ⟨K, hK⟩ := d.exists_goodK_eq_specialStab L.toFlagLeviDatum SW SV hSW hSV
  exact ⟨K, SW, SV, hSW, hSV, hK⟩

end GGPData

end GSpinGGP
