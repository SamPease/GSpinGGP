/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LeviLie
import GSpinGGP.GGP.LeviNondeg
import GSpinGGP.GGP.LeviLieWeights
import GSpinGGP.GGP.LeviEmbeddingTopology
import GSpinGGP.TraceFormula.GermExp
import GSpinGGP.Foundations.ScalarTraceCommutant
import GSpinGGP.Foundations.GSpinNearSemisimple

/-!
# The `GL`-part of a Levi subgroup

Let `M = L.Mamb` be the Levi subgroup of a flag Levi datum, `W̃ ⊆ W` and `Ṽ ⊆ V` the weight-zero
spaces of the two splittings, and `G̃ = GSpin(W̃) × GSpin(Ṽ)`. Then `M(F) = C · ι(G̃(F))`, where `C`
is the group of `m ∈ M(F)` acting trivially on `W̃`, `Ṽ`: the product of the general linear groups
of the flag steps with the centre (Thesis §9.3 (9.3.1)–(9.3.3); M. Asgari, *Local L-functions for
split spinor groups*, Canad. J. Math. 54 (2002), 673–693, §2).

## Main definitions

* `GGPData.FlagLeviDatum.wtZeroVec`: the vectors of `W̃` and `Ṽ` inside `C(W) × C(V)`.
* `GGPData.FlagLeviDatum.glPart`, `glLie`: `C` and its Lie algebra `𝔠`.
* `GGPData.FlagLeviDatum.glLieZero`: the elements of `𝔠` orthogonal to the scalars `F × F` for the
  trace form; `𝔠 = (F × F) ⊕ glLieZero`.
* `GGPData.FlagLeviDatum.IsLeviMap`: the algebra maps `Φ : C(W') × C(V') → C(W) × C(V)` underlying a
  Levi embedding, in the direct and in the swapped order.
* `GGPData.FlagLeviDatum.IsLeviMap.grpHom`: the embedding `G̃(F) → M(F)`.
-/

noncomputable section

open Module CliffordAlgebra Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-! ## Centralizers in the Levi subgroup are centralizers in `G` -/

section EigenSplit

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Separating two commuting operators by a power**: let `S` be diagonalizable with eigenvalues
among the powers `q^w`, `w ∈ ℤ` (pairwise distinct), and let `T` commute with `S`.  For some `N`, a
fixed vector of `T S^{2N}` is fixed by `S` and by `T`: on the `q^w`-eigenspace of `S` such a vector
is an eigenvector of `T` for `q^{-2Nw}`, and `T` has finitely many eigenvalues. -/
theorem exists_forall_eq_of_apply_pow_apply_eq [FiniteDimensional K V] {q : K}
    (hq : Function.Injective fun w : ℤ => q ^ w) {S T : Module.End K V} (hST : Commute S T)
    (hS : ⨆ w : ℤ, S.eigenspace (q ^ w) = ⊤) :
    ∃ N : ℕ, ∀ v, T ((S ^ (2 * N)) v) = v → S v = v ∧ T v = v := by
  classical
  have hq0 : q ≠ 0 := fun h => by
    have := @hq 1 2 (by simp [h])
    omega
  set E : ℤ → Submodule K V := fun w => S.eigenspace (q ^ w) with hE
  have hind : iSupIndep E := S.eigenspaces_iSupIndep.comp hq
  have hfin : {w | E w ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  -- the bad exponents
  have hbad : (⋃ w ∈ {w | E w ≠ ⊥} \ {0},
      {N : ℕ | T.HasEigenvalue (q ^ (-(w * (2 * N : ℕ)) : ℤ))}).Finite := by
    refine (hfin.subset Set.sdiff_subset).biUnion fun w hw => ?_
    refine Set.Finite.preimage (f := fun N : ℕ => q ^ (-(w * (2 * N : ℕ)) : ℤ)) ?_
      T.finite_hasEigenvalue
    intro a _ b _ hab
    have h1 := hq hab
    have hw0 : w ≠ 0 := hw.2
    have h2 : w * (2 * a : ℕ) = w * (2 * b : ℕ) := by omega
    have := mul_left_cancel₀ hw0 h2
    omega
  obtain ⟨N, hN⟩ := hbad.infinite_compl.nonempty
  refine ⟨N, fun v hv => ?_⟩
  have hTE : ∀ w, ∀ x ∈ E w, T x ∈ E w := fun w x hx => by
    rw [hE, Module.End.mem_eigenspace_iff] at hx ⊢
    rw [← mul_apply_eq_comp, hST.eq, mul_apply_eq_comp, hx, map_smul]
  have hSE : ∀ w, ∀ x ∈ E w, (S ^ (2 * N)) x = q ^ (w * (2 * N : ℕ)) • x := fun w x hx => by
    rw [hE, Module.End.mem_eigenspace_iff] at hx
    have : ∀ n : ℕ, (S ^ n) x = (q ^ w) ^ n • x := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_apply_eq_comp, hx, map_smul, ih, smul_smul, pow_succ']
    rw [this, zpow_mul, zpow_natCast]
  let R : ∀ w, E w →ₗ[K] E w := fun w =>
    q ^ (w * (2 * N : ℕ)) • T.restrict (hTE w)
  obtain ⟨x, hx⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' E v).mp
    (hS ▸ Submodule.mem_top : v ∈ ⨆ w, E w)
  have hx' : DFinsupp.lsum ℕ (fun w => (E w).subtype) x = v := by
    rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]; exact hx
  have hR : DFinsupp.lsum ℕ (fun w => (E w).subtype) (DFinsupp.mapRange.linearMap R x) = v := by
    have h1 : (DFinsupp.lsum ℕ fun w => (E w).subtype) ∘ₗ DFinsupp.mapRange.linearMap R =
        (T ∘ₗ (S ^ (2 * N))) ∘ₗ DFinsupp.lsum ℕ fun w => (E w).subtype := by
      ext w a
      simp only [LinearMap.comp_apply, DFinsupp.lsingle_apply, DFinsupp.mapRange.linearMap_apply,
        DFinsupp.mapRange_single, DFinsupp.lsum_single, Submodule.subtype_apply]
      rw [hSE w a a.2, map_smul]
      rfl
    have := congr($h1 x)
    simp only [LinearMap.comp_apply] at this
    rw [this, hx']
    exact hv
  have hfix : DFinsupp.mapRange.linearMap R x = x :=
    hind.dfinsupp_lsum_injective (hR.trans hx'.symm)
  have hcomp : ∀ w : ℤ, q ^ (w * (2 * N : ℕ)) • T (x w : V) = x w := fun w => by
    have := congrArg (fun y : Π₀ w, E w => ((y w : E w) : V)) hfix
    rwa [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_apply] at this
  have hzero : ∀ w : ℤ, w ≠ 0 → x w = 0 := by
    intro w hw
    by_contra h0
    have h0' : (x w : V) ≠ 0 := fun h => h0 (Subtype.ext h)
    refine hN (Set.mem_biUnion (x := w) ⟨fun hb => h0 ?_, hw⟩ ?_)
    · have : (x w : V) ∈ (⊥ : Submodule K V) := hb.le (x w).2
      exact Subtype.ext ((Submodule.mem_bot K).mp this)
    · refine Module.End.hasEigenvalue_of_hasEigenvector (x := (x w : V))
        ⟨Module.End.mem_eigenspace_iff.mpr ?_, h0'⟩
      conv_rhs => rw [← hcomp w]
      rw [smul_smul, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, one_smul]
  have hv0 : v = x 0 := by
    rw [← hx', show x = DFinsupp.single 0 (x 0) from DFinsupp.ext fun w => ?_, DFinsupp.lsum_single]
    · simp
    · by_cases hw : w = 0
      · subst hw; simp
      · rw [hzero w hw, DFinsupp.single_eq_of_ne hw]
  constructor
  · have h0 := Module.End.mem_eigenspace_iff.mp (x 0).2
    rw [zpow_zero, one_smul] at h0
    rw [hv0]; exact h0
  · have := hcomp 0
    rw [zero_mul, zpow_zero, one_smul] at this
    rw [hv0]; exact this

/-- If an algebra endomorphism is diagonalizable on a generating set, with eigenvalues among the
powers of `q`, it is diagonalizable, with eigenvalues among the powers of `q`. -/
theorem iSup_eigenspace_zpow_eq_top_of_adjoin {A : Type*} [Ring A] [Algebra K A] {q : K}
    (hq0 : q ≠ 0) (σ : A →ₐ[K] A) {s : Set A} (hs : Algebra.adjoin K s = ⊤)
    (h : ∀ a ∈ s, a ∈ ⨆ w : ℤ, Module.End.eigenspace σ.toLinearMap (q ^ w)) :
    ⨆ w : ℤ, Module.End.eigenspace σ.toLinearMap (q ^ w) = ⊤ := by
  set P := ⨆ w : ℤ, Module.End.eigenspace σ.toLinearMap (q ^ w)
  have hle : ∀ w : ℤ, Module.End.eigenspace σ.toLinearMap (q ^ w) ≤ P := fun w =>
    le_iSup (fun w : ℤ => Module.End.eigenspace σ.toLinearMap (q ^ w)) w
  have halg : ∀ r : K, algebraMap K A r ∈ P := fun r => hle 0 (by
    rw [Module.End.mem_eigenspace_iff]; simp)
  have hmul : ∀ a ∈ P, ∀ b ∈ P, a * b ∈ P := by
    intro a ha b hb
    induction ha using Submodule.iSup_induction' with
    | zero => rw [zero_mul]; exact P.zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact P.add_mem hx hy
    | mem w x hx =>
      induction hb using Submodule.iSup_induction' with
      | zero => rw [mul_zero]; exact P.zero_mem
      | add y z _ _ hy hz => rw [mul_add]; exact P.add_mem hy hz
      | mem w' y hy =>
        refine hle (w + w') ?_
        rw [Module.End.mem_eigenspace_iff] at hx hy ⊢
        simp only [AlgHom.toLinearMap_apply] at hx hy ⊢
        rw [map_mul, hx, hy, smul_mul_smul_comm, zpow_add₀ hq0]
  refine eq_top_iff.mpr fun a _ => ?_
  have ha : a ∈ Algebra.adjoin K s := hs ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap r => exact halg r
  | add x y _ _ hx hy => exact P.add_mem (hx trivial) (hy trivial)
  | mul x y _ _ hx hy => exact hmul _ (hx trivial) _ (hy trivial)

end EigenSplit

section Transfer

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

section Flag

variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {Q : QuadraticForm F V}
  {κ : Type*} [Fintype κ] {b : Basis κ F V} {wt : κ → ℤ}

/-- An element of the Levi subgroup commutes with a lift `u` of `λ(2)` up to a sign:
`m u = ε u m`, `ε² = 1`. -/
theorem exists_mul_eq_smul_mul_of_mem_flagLevi (hQ : IsNondeg Q) {u : GSpin Q}
    (hu : ∀ i, specP Q u (b i) = (2 : F) ^ wt i • b i) {m : GSpin Q}
    (hm : m ∈ flagLevi (Q := Q) b wt) : ∃ ε : F, ε ^ 2 = 1 ∧
      ((m : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ((u : (CliffordAlgebra Q)ˣ) :
        CliffordAlgebra Q) = ε • (((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          ((m : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) := by
  have hPc : specP Q m * specP Q u = specP Q u * specP Q m := by
    refine LinearEquiv.toLinearMap_injective ?_
    exact (commute_of_mem_flagLevi hm (E := (specP Q u : V →ₗ[F] V)) (c := fun w => (2 : F) ^ w)
      hu).symm
  have hker : u⁻¹ * (m * u * m⁻¹) ∈ (specP Q).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, hPc]
    group
  rw [ker_specP hQ] at hker
  obtain ⟨c, hc⟩ := hker
  have hc' : m * u * m⁻¹ = u * scalarGSpin Q c := by rw [hc, mul_inv_cancel_left]
  refine ⟨c, sq_eq_one_of_conj_eq_mul_scalarGSpin hQ hc', ?_⟩
  have h1 : m * u = u * scalarGSpin Q c * m := by rw [← hc', inv_mul_cancel_right]
  have h2 := congrArg (fun k : GSpin Q => ((k : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) h1
  simp only [Subgroup.coe_mul, Units.val_mul] at h2
  rw [h2, show ((scalarGSpin Q c : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
    algebraMap F _ (c : F) from rfl, ← Algebra.commutes, mul_assoc, ← Algebra.smul_def]

omit [FiniteDimensional F V] in
/-- Conjugation by a lift of `λ(2)` is diagonalizable on `C(V)`, with eigenvalues powers of `2`. -/
theorem iSup_eigenspace_conj_eq_top {u : GSpin Q}
    (hu : ∀ i, specP Q u (b i) = (2 : F) ^ wt i • b i) :
    ⨆ w : ℤ, Module.End.eigenspace
      (MulSemiringAction.toAlgHom F (CliffordAlgebra Q)
        (ConjAct.toConjAct (u : (CliffordAlgebra Q)ˣ))).toLinearMap ((2 : F) ^ w) = ⊤ := by
  refine iSup_eigenspace_zpow_eq_top_of_adjoin two_ne_zero _
    (CliffordAlgebra.adjoin_range_ι (Q := Q)) ?_
  rintro _ ⟨v, rfl⟩
  set P := ⨆ w : ℤ, Module.End.eigenspace
      (MulSemiringAction.toAlgHom F (CliffordAlgebra Q)
        (ConjAct.toConjAct (u : (CliffordAlgebra Q)ˣ))).toLinearMap ((2 : F) ^ w) with hP
  rw [← b.sum_repr v, map_sum]
  refine P.sum_mem fun i _ => ?_
  rw [map_smul]
  refine P.smul_mem _ (Submodule.mem_iSup_of_mem (wt i) ?_)
  rw [Module.End.mem_eigenspace_iff]
  change ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q (b i) *
    (((u : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = _
  rw [← ι_specP, hu, map_smul]

omit [FiniteDimensional F V] [Fintype κ] in
/-- An element of `GSpin(V)` commuting with a lift of `λ(2)` lies in the Levi subgroup: `P(g)`
preserves the eigenspaces of `λ(2)`. -/
theorem mem_flagLevi_of_commute_cochar_lift {u : GSpin Q}
    (hu : ∀ i, specP Q u (b i) = (2 : F) ^ wt i • b i) {g : GSpin Q} (hg : g * u = u * g) :
    g ∈ flagLevi (Q := Q) b wt := by
  have hTc : (specP Q u : V →ₗ[F] V) = cochar b wt 2 :=
    b.ext fun i => by rw [cochar_basis]; exact hu i
  refine mem_flagLevi_iff.mpr fun j => isHomog_of_comp_cochar two_zpow_injective ?_ j
  rw [← hTc]
  have := congrArg (specP Q) hg
  rw [map_mul, map_mul] at this
  exact congrArg LinearEquiv.toLinearMap this

end Flag

namespace GGPData.FlagLeviDatum

variable {d : GGPData F} (L : d.FlagLeviDatum)

/-- **Centralizers in the Levi subgroup are centralizers in `G`**: for `y ∈ M(F)` semisimple there
is `z ∈ G(F)` semisimple with `M_y(F) = G_z(F)` and `𝔩_y = 𝔤_z`. Take `z = y u^{2N}` with `u` a lift
of `λ(2)` and `N` such that no eigenvalue of `Ad y` is a nontrivial power `2^{-2Nw}`
(`exists_forall_eq_of_apply_pow_apply_eq`); the even power makes `u^{2N}` commute with `M(F)`. -/
theorem exists_grpCentralizer_eq_lieCentralizer_eq (y : ↥L.Mamb)
    (hy : IsSS F ((y : d.ambientˣ) : d.ambient)) :
    ∃ z : ↥d.G, IsSS F ((z : d.ambientˣ) : d.ambient) ∧
      grpCentralizer L.Mamb y = grpCentralizer d.G z ∧
      lieCentralizer L.lie ((y : d.ambientˣ) : d.ambient) =
        lieCentralizer d.lie ((z : d.ambientˣ) : d.ambient) := by
  obtain ⟨uW, huW⟩ := L.hsW.exists_cochar_lift d.nondeg (two_ne_zero : (2 : F) ≠ 0)
  obtain ⟨uV, huV⟩ := L.hsV.exists_cochar_lift d.nondeg_QV (two_ne_zero : (2 : F) ≠ 0)
  set u : ↥d.G := d.pair (uW, uV) with hu
  set U : d.ambient := ((u : d.ambientˣ) : d.ambient) with hU
  set Y : d.ambient := ((y : d.ambientˣ) : d.ambient) with hY
  have hUss : IsSS F U := isSS_prod (isSS_of_specP_eq_cochar_two d.nondeg huW)
    (isSS_of_specP_eq_cochar_two d.nondeg_QV huV)
  -- `M` commutes with `u` up to central signs, hence with `u²`
  have hsign : ∀ m ∈ L.Mamb, ∃ ε : F × F, ε.1 ^ 2 = 1 ∧ ε.2 ^ 2 = 1 ∧
      (m : d.ambient) * U = ((algebraMap F _ ε.1, algebraMap F _ ε.2) : d.ambient) *
        (U * m) := by
    rintro _ ⟨m, ⟨hmW, hmV⟩, rfl⟩
    obtain ⟨ε₁, h₁, e₁⟩ := exists_mul_eq_smul_mul_of_mem_flagLevi d.nondeg huW hmW
    obtain ⟨ε₂, h₂, e₂⟩ := exists_mul_eq_smul_mul_of_mem_flagLevi d.nondeg_QV huV hmV
    exact ⟨(ε₁, ε₂), h₁, h₂, Prod.ext (e₁.trans (Algebra.smul_def _ _))
      (e₂.trans (Algebra.smul_def _ _))⟩
  have hcentral : ∀ (ε : F × F) (X : d.ambient),
      ((algebraMap F _ ε.1, algebraMap F _ ε.2) : d.ambient) * X =
        X * (algebraMap F _ ε.1, algebraMap F _ ε.2) := fun ε X =>
    Prod.ext (Algebra.commutes ε.1 X.1) (Algebra.commutes ε.2 X.2)
  have hsq : ∀ m ∈ L.Mamb, Commute (m : d.ambient) (U ^ 2) := by
    intro m hm
    obtain ⟨ε, h₁, h₂, e⟩ := hsign m hm
    set E : d.ambient := (algebraMap F _ ε.1, algebraMap F _ ε.2) with hE
    have hE2 : E * E = 1 := Prod.ext
      (by
          change algebraMap F _ ε.1 * algebraMap F _ ε.1 = _
          rw [← map_mul, ← sq, h₁, map_one]; rfl)
      (by
          change algebraMap F _ ε.2 * algebraMap F _ ε.2 = _
          rw [← map_mul, ← sq, h₂, map_one]; rfl)
    change (m : d.ambient) * U ^ 2 = U ^ 2 * m
    calc (m : d.ambient) * U ^ 2 = m * U * U := by rw [sq, mul_assoc]
      _ = E * U * (m * U) := by conv_lhs => rw [e]
                                simp only [mul_assoc]
      _ = E * E * (U * U * m) := by
        rw [e]
        have h3 : U * (E * (U * (m : d.ambient))) = E * (U * (U * m)) := by
          rw [← mul_assoc U E, ← hcentral ε U, mul_assoc]
        rw [mul_assoc E U, h3]; simp only [mul_assoc]
      _ = U ^ 2 * m := by rw [hE2, one_mul, sq]
  -- the two conjugations
  let c : ConjAct d.ambientˣ →* Module.End F d.ambient :=
    DistribMulAction.toModuleEnd F d.ambient
  have hc : ∀ (g : d.ambientˣ) (a : d.ambient), c (ConjAct.toConjAct g) a = a ↔
      Commute (g : d.ambient) a := fun g a => by
    change (g : d.ambient) * a * ((g⁻¹ : d.ambientˣ) : d.ambient) = a ↔ (g : d.ambient) * a = a * g
    rw [Units.mul_inv_eq_iff_eq_mul]
  have hST : Commute (c (ConjAct.toConjAct (u : d.ambientˣ)))
      (c (ConjAct.toConjAct (y : d.ambientˣ))) := by
    obtain ⟨ε, -, -, e⟩ := hsign y y.2
    have hq : ((y : d.ambientˣ) * (u : d.ambientˣ) : d.ambientˣ) =
        ((y : d.ambientˣ) * (u : d.ambientˣ) * ((u : d.ambientˣ) * (y : d.ambientˣ))⁻¹) *
          ((u : d.ambientˣ) * (y : d.ambientˣ)) := by group
    have hE : (((y : d.ambientˣ) * (u : d.ambientˣ) *
        ((u : d.ambientˣ) * (y : d.ambientˣ))⁻¹ : d.ambientˣ) : d.ambient) =
          (algebraMap F _ ε.1, algebraMap F _ ε.2) := by
      rw [Units.val_mul, Units.mul_inv_eq_iff_eq_mul, Units.val_mul, Units.val_mul]
      exact e
    have h1 : c (ConjAct.toConjAct ((y : d.ambientˣ) * (u : d.ambientˣ) *
        ((u : d.ambientˣ) * (y : d.ambientˣ))⁻¹)) = 1 := LinearMap.ext fun a =>
      (hc _ a).mpr (by rw [hE]; exact hcentral ε a)
    have h2 : c (ConjAct.toConjAct ((y : d.ambientˣ) * (u : d.ambientˣ))) =
        c (ConjAct.toConjAct ((u : d.ambientˣ) * (y : d.ambientˣ))) := by
      rw [hq, map_mul ConjAct.toConjAct _ ((u : d.ambientˣ) * (y : d.ambientˣ)), map_mul c, h1,
        one_mul]
    rw [map_mul, map_mul, map_mul, map_mul] at h2
    exact h2.symm
  -- diagonalizability of `Ad u`
  have hS : ⨆ w : ℤ, Module.End.eigenspace (c (ConjAct.toConjAct (u : d.ambientˣ)))
      ((2 : F) ^ w) = ⊤ := by
    set P := ⨆ w : ℤ, Module.End.eigenspace (c (ConjAct.toConjAct (u : d.ambientˣ)))
      ((2 : F) ^ w) with hP
    refine eq_top_iff.mpr fun a _ => ?_
    have h1 : (LinearMap.inl F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) a.1 ∈ P := by
      have ha := (iSup_eigenspace_conj_eq_top huW).ge (Submodule.mem_top (x := a.1))
      refine (Submodule.map_le_iff_le_comap (q := P)
        (f := LinearMap.inl F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV))).mp ?_ ha
      rw [Submodule.map_iSup]
      refine iSup_mono fun w => ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hx
      rw [Module.End.mem_eigenspace_iff]
      refine Prod.ext hx ?_
      change _ * (0 : CliffordAlgebra d.QV) * _ = (2 : F) ^ w • (0 : CliffordAlgebra d.QV)
      rw [mul_zero, zero_mul, smul_zero]
    have h2 : (LinearMap.inr F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) a.2 ∈ P := by
      have ha := (iSup_eigenspace_conj_eq_top huV).ge (Submodule.mem_top (x := a.2))
      refine (Submodule.map_le_iff_le_comap (q := P)
        (f := LinearMap.inr F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV))).mp ?_ ha
      rw [Submodule.map_iSup]
      refine iSup_mono fun w => ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hx
      rw [Module.End.mem_eigenspace_iff]
      refine Prod.ext ?_ hx
      change _ * (0 : CliffordAlgebra d.QW) * _ = (2 : F) ^ w • (0 : CliffordAlgebra d.QW)
      rw [mul_zero, zero_mul, smul_zero]
    have := P.add_mem h1 h2
    rwa [show LinearMap.inl F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV) a.1 +
      LinearMap.inr F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV) a.2 = a from
        Prod.ext (add_zero _) (zero_add _)] at this
  obtain ⟨N, hN⟩ := exists_forall_eq_of_apply_pow_apply_eq two_zpow_injective hST hS
  have hyG : (y : d.ambientˣ) ∈ d.G := by
    obtain ⟨m, -, hm⟩ := y.2
    rw [← hm]; exact m.2
  set z : ↥d.G := ⟨y, hyG⟩ * u ^ (2 * N) with hz
  have hzv : ((z : d.ambientˣ) : d.ambient) = Y * (U ^ 2) ^ N := by
    rw [← pow_mul]; rfl
  -- commuting with `z` is commuting with `u` and `y`
  have hiff : ∀ a : d.ambient, Commute U a → Commute Y a →
      Commute ((z : d.ambientˣ) : d.ambient) a := fun a h1 h2 => by
    rw [hzv]; exact h2.mul_left ((h1.pow_left 2).pow_left N)
  have hiff' : ∀ a : d.ambient, Commute ((z : d.ambientˣ) : d.ambient) a →
      Commute U a ∧ Commute Y a := fun a h => by
    have h1 := (hc _ a).mpr h
    have h2 : c (ConjAct.toConjAct (z : d.ambientˣ)) =
        c (ConjAct.toConjAct (y : d.ambientˣ)) *
          c (ConjAct.toConjAct (u : d.ambientˣ)) ^ (2 * N) := by
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]; rfl
    rw [h2, mul_apply_eq_comp] at h1
    obtain ⟨h3, h4⟩ := hN a h1
    exact ⟨(hc _ a).mp h3, (hc _ a).mp h4⟩
  have hU2ss : ∀ n : ℕ, IsSS F ((U ^ 2) ^ n) := fun n => by
    rw [← pow_mul]
    induction 2 * n with
    | zero => rw [pow_zero, ← map_one (algebraMap F d.ambient)]; exact isSS_algebraMap _
    | succ k ih => rw [pow_succ]; exact isSS_mul_of_commute ((Commute.refl U).pow_left k) ih hUss
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [hzv]
    exact isSS_mul_of_commute ((hsq y y.2).pow_right N) hy (hU2ss N)
  · ext g
    simp only [grpCentralizer, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
    constructor
    · rintro ⟨hgM, hgy⟩
      have hgy' : Commute Y (g : d.ambient) := (congrArg Units.val hgy).symm
      obtain ⟨m, hm, rfl⟩ := hgM
      refine ⟨m.2, Units.ext ?_⟩
      have h1 : Commute (((z : d.ambientˣ) : d.ambient)) ((m : d.ambientˣ) : d.ambient) := by
        rw [hzv]
        exact hgy'.mul_left ((hsq _ ⟨m, hm, rfl⟩).symm.pow_left N)
      exact h1.eq.symm
    · rintro ⟨hgG, hgz⟩
      obtain ⟨h1, h2⟩ := hiff' (g : d.ambient) (congrArg Units.val hgz).symm
      have h3 : (⟨g, hgG⟩ : ↥d.G) * u = u * ⟨g, hgG⟩ := Subtype.ext (Units.ext h1.eq.symm)
      exact ⟨⟨⟨g, hgG⟩, ⟨mem_flagLevi_of_commute_cochar_lift huW (congrArg d.fst h3),
        mem_flagLevi_of_commute_cochar_lift huV (congrArg d.snd h3)⟩, rfl⟩,
          Units.ext h2.eq.symm⟩
  · have hlie : ∀ X, X ∈ L.lie ↔ X ∈ d.lie ∧ U * X = X * U := fun X => by
      change X.1 ∈ flagLeviLie d.QW L.bW L.wtW ∧ X.2 ∈ flagLeviLie d.QV L.bV L.wtV ↔ _
      rw [flagLeviLie_eq_lieCentralizer d.nondeg huW, flagLeviLie_eq_lieCentralizer d.nondeg_QV huV,
        ← mem_lieCentralizer, mem_lieCentralizer_prod (fun _ => Iff.rfl)]
      rfl
    ext X
    rw [mem_lieCentralizer, mem_lieCentralizer, hlie]
    constructor
    · rintro ⟨⟨hX, hXU⟩, hXY⟩
      exact ⟨hX, (hiff X hXU hXY).eq⟩
    · rintro ⟨hX, hXz⟩
      obtain ⟨h1, h2⟩ := hiff' X hXz
      exact ⟨⟨hX, h1.eq⟩, h2.eq⟩

end GGPData.FlagLeviDatum

end Transfer
/-! ## The `GL`-part -/

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

namespace FlagLeviDatum

variable (L : d.FlagLeviDatum)

/-- The vectors of the two weight-zero spaces `W̃ ⊆ W`, `Ṽ ⊆ V`, inside `C(W) × C(V)`. -/
def wtZeroVec : Set d.ambient :=
  {a | (∃ w ∈ wtSpan L.bW L.wtW 0, a = (ι d.QW w, 0)) ∨
    ∃ v ∈ wtSpan L.bV L.wtV 0, a = (0, ι d.QV v)}

/-- **The `GL`-part `C` of the Levi subgroup `M`** (Thesis §7.3 and §9.3 (9.3.1)–(9.3.3), the factor
`L^{GL}`): the elements of `M(F)` commuting with the weight-zero vectors, i.e. acting trivially on
`W̃` and `Ṽ`.  It is the product of the general linear groups of the flag steps with the centre
`F^× × F^×`, and `M(F) = C · ι(G̃(F))`, the two meeting in the centre.  (It is not defined as the
centralizer of `ι(G̃(F))`, which is larger when `W̃` is a plane, `SO(W̃)` being commutative.) -/
def glPart : Subgroup d.ambientˣ :=
  L.Mamb ⊓ (Subalgebra.centralizer F L.wtZeroVec).toSubmonoid.units

/-- **The Lie algebra `𝔠` of the `GL`-part**: the elements of `𝔩` commuting with the weight-zero
vectors.  It contains the scalars `F × F`. -/
def glLie : LieSubalgebra F d.ambient :=
  L.lie ⊓ lieSubalgebraOfSubalgebra F _ (Subalgebra.centralizer F L.wtZeroVec)

theorem mem_glLie {X : d.ambient} :
    X ∈ L.glLie ↔ X ∈ L.lie ∧ ∀ a ∈ L.wtZeroVec, a * X = X * a :=
  LieSubalgebra.mem_inf _ _ _

theorem mem_glPart {c : d.ambientˣ} :
    c ∈ L.glPart ↔ c ∈ L.Mamb ∧ ∀ a ∈ L.wtZeroVec, a * (c : d.ambient) = c * a := by
  refine and_congr_right fun _ => ⟨fun h => h.1, fun h => ⟨h, fun a ha => ?_⟩⟩
  exact (show Commute a (c : d.ambient) from h a ha).units_inv_right.eq

theorem glPart_le : L.glPart ≤ L.Mamb := inf_le_left

theorem Mamb_le : L.Mamb ≤ d.G := by
  rintro _ ⟨g, -, rfl⟩
  exact g.2

theorem isClosed_glPart : IsClosed (L.glPart : Set d.ambientˣ) := by
  have h : (L.glPart : Set d.ambientˣ) = (L.Mamb : Set d.ambientˣ) ∩
      ⋂ a ∈ L.wtZeroVec, {c : d.ambientˣ | a * (c : d.ambient) = c * a} := by
    ext c
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact L.mem_glPart
  rw [h]
  exact L.isClosed_Mamb.inter (isClosed_biInter fun a _ => isClosed_eq
    (continuous_const.mul Units.continuous_val) (Units.continuous_val.mul continuous_const))

/-- `C` is locally compact (a closed subgroup of `(C(W) × C(V))ˣ`). -/
instance locallyCompactSpace_glPart : LocallyCompactSpace ↥L.glPart :=
  subgroup_locallyCompactSpace_of_isClosed F d.ambient L.glPart L.isClosed_glPart

theorem glLie_le : L.glLie ≤ L.lie := inf_le_left

/-- **The part of `𝔠` orthogonal to the scalars `F × F`** for the trace form: the elements whose
two components have trace zero (Thesis §9.3; for `GL_n` with its centre these are the matrices
paired with the scalar making the trace of the Clifford multiplication vanish).  It is
orthogonal to the image of `𝔤̃` (`IsLeviMap.bilin_glLieZero_map`), and `𝔩_y` is the direct sum of it
and the image of `𝔤̃_t`, for every `t ∈ G̃(F)` with image `y` (`IsLeviMap.isIdealSum_levi`). -/
def glLieZero : LieSubalgebra F d.ambient where
  toSubmodule := L.glLie.toSubmodule ⊓
    (LinearMap.ker (d.bilin (1, 0)) ⊓ LinearMap.ker (d.bilin (0, 1)))
  lie_mem' := by
    rintro X Y ⟨hX, -⟩ ⟨hY, -⟩
    have key : ∀ z : d.ambient, z * X = X * z → d.bilin z ⁅X, Y⁆ = 0 := fun z hz => by
      rw [Ring.lie_def, ← bilin_lie_invariant, hz, sub_self, map_zero, LinearMap.zero_apply]
    exact ⟨L.glLie.lie_mem hX hY, key _ (Prod.ext (by simp) (by simp)),
      key _ (Prod.ext (by simp) (by simp))⟩

theorem mem_glLieZero {X : d.ambient} :
    X ∈ L.glLieZero ↔ X ∈ L.glLie ∧ d.bilin (1, 0) X = 0 ∧ d.bilin (0, 1) X = 0 :=
  Iff.rfl

/-- **The algebra maps underlying a Levi embedding** (Thesis §5.1.2, §9.3 (9.3.1)–(9.3.3);
`IsLeviEmbedding`):
`Φ = C(jW) × C(jV) : C(W') × C(V') → C(W) × C(V)` for isometric embeddings `jW : W' → W`,
`jV : V' → V` onto the weight-zero spaces of `L`, or, in the swapped order, for `jW : V' → W`,
`jV : W' → V`. -/
def IsLeviMap (L : d.FlagLeviDatum) {d' : GGPData F} (Φ : d'.ambient →ₐ[F] d.ambient) : Prop :=
  (∃ (jW : d'.QW →qᵢ d.QW) (jV : d'.QV →qᵢ d.QV),
    wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap ∧
    wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap ∧
    Φ = ((CliffordAlgebra.map jW).comp (AlgHom.fst F _ _)).prod
      ((CliffordAlgebra.map jV).comp (AlgHom.snd F _ _))) ∨
  (∃ (jW : d'.QV →qᵢ d.QW) (jV : d'.QW →qᵢ d.QV),
    wtSpan L.bW L.wtW 0 = LinearMap.range jW.toLinearMap ∧
    wtSpan L.bV L.wtV 0 = LinearMap.range jV.toLinearMap ∧
    Φ = ((CliffordAlgebra.map jW).comp (AlgHom.snd F _ _)).prod
      ((CliffordAlgebra.map jV).comp (AlgHom.fst F _ _)))

variable {L} {d' : GGPData F} {Φ : d'.ambient →ₐ[F] d.ambient}

namespace IsLeviMap

theorem injective (hΦ : L.IsLeviMap Φ) : Function.Injective Φ := by
  rcases hΦ with ⟨jW, jV, -, -, rfl⟩ | ⟨jW, jV, -, -, rfl⟩
  · exact fun a c h =>
      Prod.ext (map_injective_of_injective jW (injective_of_isNondeg jW d'.nondeg) congr($h.1))
        (map_injective_of_injective jV (injective_of_isNondeg jV d'.nondeg_QV) congr($h.2))
  · exact fun a c h =>
      Prod.ext (map_injective_of_injective jV (injective_of_isNondeg jV d'.nondeg) congr($h.2))
        (map_injective_of_injective jW (injective_of_isNondeg jW d'.nondeg_QV) congr($h.1))

/-- Commuting with the weight-zero vectors, on the two components. -/
theorem _root_.GSpinGGP.GGPData.FlagLeviDatum.forall_wtZeroVec_iff (L : d.FlagLeviDatum)
    {X : d.ambient} : (∀ a ∈ L.wtZeroVec, a * X = X * a) ↔
      (∀ w ∈ wtSpan L.bW L.wtW 0, Commute X.1 (ι d.QW w)) ∧
        ∀ v ∈ wtSpan L.bV L.wtV 0, Commute X.2 (ι d.QV v) := by
  constructor
  · intro h
    refine ⟨fun w hw => ?_, fun v hv => ?_⟩
    · have := congrArg Prod.fst (h _ (Or.inl ⟨w, hw, rfl⟩))
      exact this.symm
    · have := congrArg Prod.snd (h _ (Or.inr ⟨v, hv, rfl⟩))
      exact this.symm
  · rintro ⟨h1, h2⟩ a (⟨w, hw, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact Prod.ext (h1 w hw).eq.symm (by simp)
    · exact Prod.ext (by simp) (h2 v hv).eq.symm

/-- Commuting with the vectors of the image of an isometric embedding `j` is commuting with the
image of `C(j)`. -/
theorem _root_.GSpinGGP.forall_commute_ι_iff {V V' : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V'] [Module.Finite F V'] {Q : QuadraticForm F V}
    {Q' : QuadraticForm F V'} (j : Q' →qᵢ Q) {S : Submodule F V}
    (hS : S = LinearMap.range j.toLinearMap)
    {x : CliffordAlgebra Q} :
    (∀ w ∈ S, Commute x (ι Q w)) ↔ ∀ b, Commute x (CliffordAlgebra.map j b) := by
  subst hS
  constructor
  · intro h b
    refine commute_algHom_of_commute_ι (CliffordAlgebra.map j) (fun w => ?_) b
    rw [CliffordAlgebra.map_apply_ι]
    exact h _ ⟨w, rfl⟩
  · rintro h _ ⟨w, rfl⟩
    have := h (ι Q' w)
    rwa [CliffordAlgebra.map_apply_ι] at this

/-- **An element commutes with the image of `Φ` once it commutes with the weight-zero vectors.** -/
theorem commute_iff (hΦ : L.IsLeviMap Φ) {X : d.ambient} :
    (∀ a ∈ L.wtZeroVec, a * X = X * a) ↔ ∀ b, Commute X (Φ b) := by
  rw [L.forall_wtZeroVec_iff]
  rcases hΦ with ⟨jW, jV, hW, hV, rfl⟩ | ⟨jW, jV, hW, hV, rfl⟩
  · rw [forall_commute_ι_iff jW hW, forall_commute_ι_iff jV hV]
    exact ⟨fun h b => Prod.ext (h.1 b.1).eq (h.2 b.2).eq,
      fun h => ⟨fun b => congrArg Prod.fst (h (b, 0)).eq, fun b => congrArg Prod.snd (h (0, b)).eq⟩⟩
  · rw [forall_commute_ι_iff jW hW, forall_commute_ι_iff jV hV]
    exact ⟨fun h b => Prod.ext (h.1 b.2).eq (h.2 b.1).eq,
      fun h => ⟨fun b => congrArg Prod.fst (h (0, b)).eq, fun b => congrArg Prod.snd (h (b, 0)).eq⟩⟩

theorem map_mem_lie (hΦ : L.IsLeviMap Φ) {Y : d'.ambient} (hY : Y ∈ d'.lie) : Φ Y ∈ L.lie := by
  rcases hΦ with ⟨jW, jV, hW, hV, rfl⟩ | ⟨jW, jV, hW, hV, rfl⟩
  · exact ⟨map_mem_flagLeviLie jW d'.nondeg L.bW L.wtW L.hsW.orth hW hY.1,
      map_mem_flagLeviLie jV d'.nondeg_QV L.bV L.wtV L.hsV.orth hV hY.2⟩
  · exact ⟨map_mem_flagLeviLie jW d'.nondeg_QV L.bW L.wtW L.hsW.orth hW hY.2,
      map_mem_flagLeviLie jV d'.nondeg L.bV L.wtV L.hsV.orth hV hY.1⟩

/-- **`𝔩 = 𝔠 + Φ(𝔤̃)`** (`exists_commute_map_sub` on the two factors). -/
theorem exists_sub_mem_glLie (hΦ : L.IsLeviMap Φ) {X : d.ambient} (hX : X ∈ L.lie) :
    ∃ Y ∈ d'.lie, X - Φ Y ∈ L.glLie := by
  suffices h : ∃ Y ∈ d'.lie, ∀ b, Commute (X - Φ Y) (Φ b) by
    obtain ⟨Y, hY, hc⟩ := h
    exact ⟨Y, hY, L.mem_glLie.mpr ⟨L.lie.sub_mem hX (hΦ.map_mem_lie hY), hΦ.commute_iff.mpr hc⟩⟩
  rcases hΦ with ⟨jW, jV, hW, hV, rfl⟩ | ⟨jW, jV, hW, hV, rfl⟩
  · obtain ⟨YW, hYW, hcW⟩ := exists_commute_map_sub jW d'.nondeg L.bW L.wtW hW hX.1
    obtain ⟨YV, hYV, hcV⟩ := exists_commute_map_sub jV d'.nondeg_QV L.bV L.wtV hV hX.2
    exact ⟨(YW, YV), ⟨hYW, hYV⟩, fun b => Prod.ext (hcW _).eq (hcV _).eq⟩
  · obtain ⟨YW, hYW, hcW⟩ := exists_commute_map_sub jW d'.nondeg_QV L.bW L.wtW hW hX.1
    obtain ⟨YV, hYV, hcV⟩ := exists_commute_map_sub jV d'.nondeg L.bV L.wtV hV hX.2
    exact ⟨(YV, YW), ⟨hYV, hYW⟩, fun b => Prod.ext (hcW _).eq (hcV _).eq⟩

/-- `Φ` maps `G̃(F)` into `M(F)`, on the underlying elements of `G(F)`: in the direct order
`(g_W, g_V) ↦ (GSpin(jW) g_W, GSpin(jV) g_V)`. -/
theorem map_mem_Mamb (hΦ : L.IsLeviMap Φ) (g : ↥d'.G) :
    Units.map Φ.toMonoidHom (g : d'.ambientˣ) ∈ L.Mamb := by
  rcases hΦ with ⟨jW, jV, hW, hV, rfl⟩ | ⟨jW, jV, hW, hV, rfl⟩
  · exact ⟨d.pair (GSpin.map jW d'.nondeg (d'.fst g), GSpin.map jV d'.nondeg_QV (d'.snd g)),
      ⟨GSpin.map_mem_flagLevi jW d'.nondeg L.bW L.wtW L.hsW.orth hW _,
        GSpin.map_mem_flagLevi jV d'.nondeg_QV L.bV L.wtV L.hsV.orth hV _⟩, Units.ext rfl⟩
  · exact ⟨d.pair (GSpin.map jW d'.nondeg_QV (d'.snd g), GSpin.map jV d'.nondeg (d'.fst g)),
      ⟨GSpin.map_mem_flagLevi jW d'.nondeg_QV L.bW L.wtW L.hsW.orth hW _,
        GSpin.map_mem_flagLevi jV d'.nondeg L.bV L.wtV L.hsV.orth hV _⟩, Units.ext rfl⟩

/-- **The embedding `ι : G̃(F) → M(F)`** given by `Φ`. -/
def grpHom (hΦ : L.IsLeviMap Φ) : ↥d'.G →* ↥L.Mamb :=
  ((Units.map Φ.toMonoidHom).comp d'.G.subtype).codRestrict _ hΦ.map_mem_Mamb

theorem coe_grpHom (hΦ : L.IsLeviMap Φ) (g : ↥d'.G) :
    ((hΦ.grpHom g : d.ambientˣ) : d.ambient) = Φ ((g : d'.ambientˣ) : d'.ambient) := rfl

theorem coe_inv_grpHom (hΦ : L.IsLeviMap Φ) (g : ↥d'.G) :
    (((hΦ.grpHom g : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) =
      Φ (((g : d'.ambientˣ)⁻¹ : d'.ambientˣ) : d'.ambient) := rfl

theorem commute_of_mem_glPart (hΦ : L.IsLeviMap Φ) {c : d.ambientˣ} (hc : c ∈ L.glPart)
    (b : d'.ambient) : Commute (c : d.ambient) (Φ b) :=
  hΦ.commute_iff.mp (L.mem_glPart.mp hc).2 b

theorem commute_of_mem_glLie (hΦ : L.IsLeviMap Φ) {X : d.ambient} (hX : X ∈ L.glLie)
    (b : d'.ambient) : Commute X (Φ b) :=
  hΦ.commute_iff.mp (L.mem_glLie.mp hX).2 b

/-- **`M(F) = C · ι(G̃(F))`** (Thesis §9.3 (9.3.1)–(9.3.3)): the block of `m` on each
weight-zero space is from `GSpin` of that space (`exists_specP_map_eq_of_mem_flagLevi`). -/
theorem exists_mul_eq (hΦ : L.IsLeviMap Φ) {m : d.ambientˣ} (hm : m ∈ L.Mamb) :
    ∃ c ∈ L.glPart, ∃ g : ↥d'.G, m = c * (hΦ.grpHom g : d.ambientˣ) := by
  suffices h : ∃ g : ↥d'.G, ∀ b, Commute ((m * (hΦ.grpHom g : d.ambientˣ)⁻¹ : d.ambientˣ) :
      d.ambient) (Φ b) by
    obtain ⟨g, hg⟩ := h
    exact ⟨_, L.mem_glPart.mpr ⟨L.Mamb.mul_mem hm (L.Mamb.inv_mem (hΦ.grpHom g).2),
      hΦ.commute_iff.mpr hg⟩, g, by group⟩
  -- one factor: `m = c · C(j) h` with `c` acting trivially on `im j`
  have key : ∀ {V V' : Type} [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
      [Module.Finite F V'] {Q : QuadraticForm F V} {Q' : QuadraticForm F V'} (j : Q' →qᵢ Q)
      (hQ' : IsNondeg Q')
      (m : GSpin Q) (h : GSpin Q'), (∀ y, specP Q (GSpin.map j hQ' h) (j y) = specP Q m (j y)) →
      ∀ b, Commute (((m * (GSpin.map j hQ' h)⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) :
        CliffordAlgebra Q) (CliffordAlgebra.map j b) := by
    intro V V' _ _ _ _ _ Q Q' j hQ' m h hh b
    refine commute_cliffordMap_of_specP_eq j (fun w => ?_) b
    have h1 : specP Q (GSpin.map j hQ' h)⁻¹ (j w) = j (specP Q' h⁻¹ w) := by
      rw [← map_inv]; exact specP_map_apply j hQ' h⁻¹ w
    have h2 : specP Q (GSpin.map j hQ' h) (j (specP Q' h⁻¹ w)) = j w := by
      rw [← h1]
      exact specP_inv_apply_apply (GSpin.map j hQ' h) (j w)
    rw [specP_mul_apply, h1, ← hh, h2]
  obtain ⟨m, ⟨hmW, hmV⟩, rfl⟩ := hm
  rcases hΦ with ⟨jW, jV, hW, hV, rfl⟩ | ⟨jW, jV, hW, hV, rfl⟩
  · obtain ⟨hw, hhw⟩ := exists_specP_map_eq_of_mem_flagLevi d.nondeg d'.nondeg L.hsW jW hW hmW
    obtain ⟨hv, hhv⟩ := exists_specP_map_eq_of_mem_flagLevi d.nondeg_QV d'.nondeg_QV L.hsV jV hV hmV
    exact ⟨d'.pair (hw, hv), fun b => Prod.ext (key jW d'.nondeg _ hw hhw b.1).eq
      (key jV d'.nondeg_QV _ hv hhv b.2).eq⟩
  · obtain ⟨hw, hhw⟩ := exists_specP_map_eq_of_mem_flagLevi d.nondeg d'.nondeg_QV L.hsW jW hW hmW
    obtain ⟨hv, hhv⟩ := exists_specP_map_eq_of_mem_flagLevi d.nondeg_QV d'.nondeg L.hsV jV hV hmV
    exact ⟨d'.pair (hv, hw), fun b => Prod.ext (key jW d'.nondeg_QV _ hw hhw b.2).eq
      (key jV d'.nondeg _ hv hhv b.1).eq⟩

/-- `dim V = dim W̃ + 2n` for a flag splitting whose weight-zero space is the image of an isometric
embedding of `W̃`. -/
theorem _root_.GSpinGGP.exists_finrank_eq_add_two_mul_of_wtSpan_zero {V V' κ : Type*}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [AddCommGroup V'] [Module F V']
    [FiniteDimensional F V'] [Fintype κ] {Q : QuadraticForm F V} {Q' : QuadraticForm F V'}
    {b : Basis κ F V} {wt : κ → ℤ} {Fl : IsotropicFlag Q} (hQ : IsNondeg Q)
    (hs : IsFlagSplitting Fl b wt) (j : Q' →qᵢ Q) (hj : IsNondeg Q')
    (h0 : wtSpan b wt 0 = LinearMap.range j.toLinearMap) :
    ∃ n : ℕ, finrank F V = finrank F V' + 2 * n := by
  refine ⟨Fintype.card {i // 0 < wt i}, ?_⟩
  rw [← finrank_orthogonal_range_of_wtSpan_zero hQ hs.orth j hj h0,
    ← Submodule.finrank_add_eq_of_isCompl (isCompl_range_orthogonal j hj),
    LinearMap.finrank_range_of_inj (injective_of_isNondeg j hj)]

/-- The trace form of `d` in terms of scalar traces. -/
theorem _root_.GSpinGGP.GGPData.bilin_eq_scalarTrace (d : GGPData F) (X Y : d.ambient) :
    d.bilin X Y = 2 ^ finrank F (Fin d.m → F) * scalarTrace d.QW (X.1 * Y.1) +
      2 ^ finrank F d.V * scalarTrace d.QV (X.2 * Y.2) := by
  rw [bilin_apply, trace_mulLeft_prod]
  simp only [Prod.fst_mul, Prod.snd_mul, trace_mulLeft_eq_two_pow_mul_scalarTrace]

/-- **The trace form along `Φ`** rescales the two factors by even powers of `2`, i.e. by squares
`α²`, `β²`, which in general differ (`dim W − dim W̃` and `dim V − dim Ṽ` are twice the dimensions
of the tops of the two flags). -/
theorem exists_bilin_map (hΦ : L.IsLeviMap Φ) : ∃ α β : F, α ≠ 0 ∧ β ≠ 0 ∧
    ∀ X Y : d'.ambient, d.bilin (Φ X) (Φ Y) =
      d'.bilin ((algebraMap F _ (α ^ 2), algebraMap F _ (β ^ 2)) * X) Y := by
  have h2 : ∀ n : ℕ, (2 : F) ^ n ≠ 0 := fun n => pow_ne_zero n two_ne_zero
  rcases hΦ with ⟨jW, jV, hW, hV, rfl⟩ | ⟨jW, jV, hW, hV, rfl⟩
  · obtain ⟨n, hn⟩ := exists_finrank_eq_add_two_mul_of_wtSpan_zero d.nondeg L.hsW jW d'.nondeg hW
    obtain ⟨k, hk⟩ := exists_finrank_eq_add_two_mul_of_wtSpan_zero d.nondeg_QV L.hsV jV
      d'.nondeg_QV hV
    refine ⟨2 ^ n, 2 ^ k, h2 n, h2 k, fun X Y => ?_⟩
    have e1 : scalarTrace d.QW (CliffordAlgebra.map jW X.1 * CliffordAlgebra.map jW Y.1) =
        scalarTrace d'.QW (X.1 * Y.1) := by rw [← map_mul, scalarTrace_map]
    have e2 : scalarTrace d.QV (CliffordAlgebra.map jV X.2 * CliffordAlgebra.map jV Y.2) =
        scalarTrace d'.QV (X.2 * Y.2) := by rw [← map_mul, scalarTrace_map]
    rw [bilin_eq_scalarTrace, bilin_eq_scalarTrace, hn, hk]
    simp only [Prod.fst_mul, Prod.snd_mul, ← Algebra.smul_def, smul_mul_assoc, map_smul,
      smul_eq_mul]
    refine (congrArg₂ (fun s t => (2 : F) ^ _ * s + 2 ^ _ * t) e1 e2).trans ?_
    ring
  · obtain ⟨n, hn⟩ := exists_finrank_eq_add_two_mul_of_wtSpan_zero d.nondeg L.hsW jW
      d'.nondeg_QV hW
    obtain ⟨k, hk⟩ := exists_finrank_eq_add_two_mul_of_wtSpan_zero d.nondeg_QV L.hsV jV
      d'.nondeg hV
    refine ⟨2 ^ k, 2 ^ n, h2 k, h2 n, fun X Y => ?_⟩
    have e1 : scalarTrace d.QW (CliffordAlgebra.map jW X.2 * CliffordAlgebra.map jW Y.2) =
        scalarTrace d'.QV (X.2 * Y.2) := by rw [← map_mul, scalarTrace_map]
    have e2 : scalarTrace d.QV (CliffordAlgebra.map jV X.1 * CliffordAlgebra.map jV Y.1) =
        scalarTrace d'.QW (X.1 * Y.1) := by rw [← map_mul, scalarTrace_map]
    rw [bilin_eq_scalarTrace, bilin_eq_scalarTrace, hn, hk]
    simp only [Prod.fst_mul, Prod.snd_mul, ← Algebra.smul_def, smul_mul_assoc, map_smul,
      smul_eq_mul]
    refine (congrArg₂ (fun s t => (2 : F) ^ _ * s + 2 ^ _ * t) e1 e2).trans ?_
    ring

/-- `glLieZero` in terms of scalar traces: both components have scalar trace `0`. -/
theorem _root_.GSpinGGP.GGPData.FlagLeviDatum.mem_glLieZero_iff_scalarTrace (L : d.FlagLeviDatum)
    {X : d.ambient} : X ∈ L.glLieZero ↔
      X ∈ L.glLie ∧ scalarTrace d.QW X.1 = 0 ∧ scalarTrace d.QV X.2 = 0 := by
  rw [L.mem_glLieZero, bilin_eq_scalarTrace, bilin_eq_scalarTrace]
  simp

/-- **`glLieZero ⊥ im Φ`** for the trace form: the scalar trace is multiplicative on the commutant
(`scalarTrace_mul_map_of_commute_of_finiteDimensional`). -/
theorem bilin_glLieZero_map (hΦ : L.IsLeviMap Φ) {Z : d.ambient} (hZ : Z ∈ L.glLieZero)
    (Y : d'.ambient) : d.bilin Z (Φ Y) = 0 := by
  obtain ⟨hZl, h1, h2⟩ := L.mem_glLieZero_iff_scalarTrace.mp hZ
  obtain ⟨hZL, hZc⟩ := L.mem_glLie.mp hZl
  obtain ⟨hcW, hcV⟩ := L.forall_wtZeroVec_iff.mp hZc
  have hW0 : Z.1 ∈ evenOdd d.QW 0 := by rw [← even_toSubmodule]; exact hZL.1.1.1
  have hV0 : Z.2 ∈ evenOdd d.QV 0 := by rw [← even_toSubmodule]; exact hZL.2.1.1
  rw [bilin_eq_scalarTrace]
  rcases hΦ with ⟨jW, jV, hW, hV, rfl⟩ | ⟨jW, jV, hW, hV, rfl⟩
  · have e1 : scalarTrace d.QW (Z.1 * CliffordAlgebra.map jW Y.1) = 0 := by
      rw [scalarTrace_mul_map_of_commute_of_finiteDimensional jW hW0
        (fun w => hcW _ (hW ▸ ⟨w, rfl⟩)), h1, zero_mul]
    have e2 : scalarTrace d.QV (Z.2 * CliffordAlgebra.map jV Y.2) = 0 := by
      rw [scalarTrace_mul_map_of_commute_of_finiteDimensional jV hV0
        (fun w => hcV _ (hV ▸ ⟨w, rfl⟩)), h2, zero_mul]
    exact (congrArg₂ (fun s t => (2 : F) ^ _ * s + 2 ^ _ * t) e1 e2).trans (by ring)
  · have e1 : scalarTrace d.QW (Z.1 * CliffordAlgebra.map jW Y.2) = 0 := by
      rw [scalarTrace_mul_map_of_commute_of_finiteDimensional jW hW0
        (fun w => hcW _ (hW ▸ ⟨w, rfl⟩)), h1, zero_mul]
    have e2 : scalarTrace d.QV (Z.2 * CliffordAlgebra.map jV Y.1) = 0 := by
      rw [scalarTrace_mul_map_of_commute_of_finiteDimensional jV hV0
        (fun w => hcV _ (hV ▸ ⟨w, rfl⟩)), h2, zero_mul]
    exact (congrArg₂ (fun s t => (2 : F) ^ _ * s + 2 ^ _ * t) e1 e2).trans (by ring)

/-- The scalars `F × F` are the image of the scalars of `𝔤̃`. -/
theorem exists_map_eq_scalar (hΦ : L.IsLeviMap Φ) (r s : F) : ∃ r' s' : F,
    Φ (algebraMap F _ r', algebraMap F _ s') = (algebraMap F _ r, algebraMap F _ s) := by
  rcases hΦ with ⟨jW, jV, hW, hV, rfl⟩ | ⟨jW, jV, hW, hV, rfl⟩
  · exact ⟨r, s, Prod.ext (AlgHom.commutes (CliffordAlgebra.map jW) r)
      (AlgHom.commutes (CliffordAlgebra.map jV) s)⟩
  · exact ⟨s, r, Prod.ext (AlgHom.commutes (CliffordAlgebra.map jW) r)
      (AlgHom.commutes (CliffordAlgebra.map jV) s)⟩

theorem _root_.GSpinGGP.GGPData.scalar_mem_lie (d : GGPData F) (r s : F) :
    ((algebraMap F _ r, algebraMap F _ s) : d.ambient) ∈ d.lie :=
  ⟨(Algebra.algebraMap_eq_smul_one (A := CliffordAlgebra d.QW) r).symm ▸
      (gspin d.QW).smul_mem r (one_mem_gspin d.QW),
    (Algebra.algebraMap_eq_smul_one (A := CliffordAlgebra d.QV) s).symm ▸
      (gspin d.QV).smul_mem s (one_mem_gspin d.QV)⟩

theorem _root_.GSpinGGP.GGPData.commute_scalar (d : GGPData F) (r s : F) (X : d.ambient) :
    Commute ((algebraMap F _ r, algebraMap F _ s) : d.ambient) X :=
  Prod.ext (Algebra.commutes r X.1) (Algebra.commutes s X.2)

theorem _root_.GSpinGGP.GGPData.FlagLeviDatum.scalar_mem_lie (L : d.FlagLeviDatum) (r s : F) :
    ((algebraMap F _ r, algebraMap F _ s) : d.ambient) ∈ L.lie := by
  obtain ⟨t, -, ht⟩ := L.exists_lie_eq_lieCentralizer
  rw [ht]
  exact mem_lieCentralizer.mpr ⟨d.scalar_mem_lie r s, (d.commute_scalar r s _).eq.symm⟩

theorem _root_.GSpinGGP.GGPData.FlagLeviDatum.scalar_mem_glLie (L : d.FlagLeviDatum) (r s : F) :
    ((algebraMap F _ r, algebraMap F _ s) : d.ambient) ∈ L.glLie :=
  L.mem_glLie.mpr ⟨L.scalar_mem_lie r s, fun a _ => (d.commute_scalar r s a).eq.symm⟩

/-- `X − (τ(X_W), τ(X_V)) ∈ glLieZero` for `X ∈ 𝔠`, with `τ` the scalar trace:
`𝔠 = (F × F) ⊕ glLieZero`. -/
theorem _root_.GSpinGGP.GGPData.FlagLeviDatum.sub_scalar_mem_glLieZero (L : d.FlagLeviDatum)
    {X : d.ambient} (hX : X ∈ L.glLie) :
    X - (algebraMap F _ (scalarTrace d.QW X.1), algebraMap F _ (scalarTrace d.QV X.2)) ∈
      L.glLieZero := by
  rw [L.mem_glLieZero_iff_scalarTrace]
  refine ⟨L.glLie.sub_mem hX (L.scalar_mem_glLie _ _), ?_, ?_⟩
  · rw [Prod.fst_sub, map_sub, scalarTrace_algebraMap, sub_self]
  · rw [Prod.snd_sub, map_sub, scalarTrace_algebraMap, sub_self]

/-- **`𝔩 = glLieZero + Φ(𝔤̃)`**. -/
theorem exists_sub_mem_glLieZero (hΦ : L.IsLeviMap Φ) {X : d.ambient} (hX : X ∈ L.lie) :
    ∃ Y ∈ d'.lie, X - Φ Y ∈ L.glLieZero := by
  obtain ⟨Y, hY, hXY⟩ := hΦ.exists_sub_mem_glLie hX
  obtain ⟨r, s, hrs⟩ := hΦ.exists_map_eq_scalar (scalarTrace d.QW (X - Φ Y).1)
    (scalarTrace d.QV (X - Φ Y).2)
  refine ⟨Y + (algebraMap F _ r, algebraMap F _ s), d'.lie.add_mem hY (d'.scalar_mem_lie r s), ?_⟩
  rw [map_add, hrs, ← sub_sub]
  exact L.sub_scalar_mem_glLieZero hXY

/-- `glLieZero ∩ Φ(𝔤̃) = 0`: the intersection is made of scalars (`eq_algebraMap_of_commute_map_ι`),
of trace zero. -/
theorem eq_zero_of_map_mem_glLieZero (hΦ : L.IsLeviMap Φ) {Y : d'.ambient} (hY : Y ∈ d'.lie)
    (h : Φ Y ∈ L.glLieZero) : Φ Y = 0 := by
  obtain ⟨hl, h1, h2⟩ := L.mem_glLieZero_iff_scalarTrace.mp h
  obtain ⟨hcW, hcV⟩ := L.forall_wtZeroVec_iff.mp (L.mem_glLie.mp hl).2
  -- one factor
  have key : ∀ {V V' : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      [AddCommGroup V'] [Module F V'] [FiniteDimensional F V']
      {Q : QuadraticForm F V} {Q' : QuadraticForm F V'} (j : Q' →qᵢ Q) (_ : IsNondeg Q')
      (y : CliffordAlgebra Q'), y ∈ gspin Q' →
      (∀ w, Commute (CliffordAlgebra.map j y) (ι Q (j w))) →
      scalarTrace Q (CliffordAlgebra.map j y) = 0 → CliffordAlgebra.map j y = 0 := by
    intro V V' _ _ _ _ _ _ Q Q' j hQ' y hy hc h0
    obtain ⟨r, rfl⟩ := eq_algebraMap_of_commute_map_ι j hQ' hy hc
    rw [AlgHom.commutes, scalarTrace_algebraMap] at h0
    rw [h0, map_zero, map_zero]
  rcases hΦ with ⟨jW, jV, hW, hV, rfl⟩ | ⟨jW, jV, hW, hV, rfl⟩
  · exact Prod.ext (key jW d'.nondeg Y.1 hY.1 (fun w => hcW _ (hW ▸ ⟨w, rfl⟩)) h1)
      (key jV d'.nondeg_QV Y.2 hY.2 (fun w => hcV _ (hV ▸ ⟨w, rfl⟩)) h2)
  · exact Prod.ext (key jW d'.nondeg_QV Y.2 hY.2 (fun w => hcW _ (hW ▸ ⟨w, rfl⟩)) h1)
      (key jV d'.nondeg Y.1 hY.1 (fun w => hcV _ (hV ▸ ⟨w, rfl⟩)) h2)

/-! ### The centralizer of `ι(t)` -/

/-- **`Φ(𝔤̃_t)`**, as a Lie subalgebra of `𝔩`. -/
def lieMap (_ : L.IsLeviMap Φ) (t : ↥d'.G) : LieSubalgebra F d.ambient :=
  (lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient)).map Φ.toLieHom

theorem mem_lieMap (hΦ : L.IsLeviMap Φ) (t : ↥d'.G) {X : d.ambient} :
    X ∈ hΦ.lieMap t ↔
      ∃ Y ∈ lieCentralizer d'.lie ((t : d'.ambientˣ) : d'.ambient), Φ Y = X :=
  LieSubalgebra.mem_map _ _ _

/-- **`M_{ι t} = C · ι(G̃_t)`**. -/
theorem exists_mul_eq_of_mem_grpCentralizer (hΦ : L.IsLeviMap Φ) (t : ↥d'.G) {g : d.ambientˣ}
    (hg : g ∈ grpCentralizer L.Mamb (hΦ.grpHom t : d.ambientˣ)) :
    ∃ c ∈ L.glPart, ∃ h : ↥d'.G, (h : d'.ambientˣ) ∈ grpCentralizer d'.G (t : d'.ambientˣ) ∧
      g = c * (hΦ.grpHom h : d.ambientˣ) := by
  obtain ⟨hgM, hgt⟩ := Subgroup.mem_inf.mp hg
  obtain ⟨c, hc, h, rfl⟩ := hΦ.exists_mul_eq hgM
  refine ⟨c, hc, h, Subgroup.mem_inf.mpr ⟨h.2, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩, rfl⟩
  have hct : c * (hΦ.grpHom t : d.ambientˣ) = (hΦ.grpHom t : d.ambientˣ) * c :=
    Units.ext (hΦ.commute_of_mem_glPart hc _).eq
  have h1 := Subgroup.mem_centralizer_singleton_iff.mp hgt
  have h2 : (hΦ.grpHom h : d.ambientˣ) * (hΦ.grpHom t : d.ambientˣ) =
      (hΦ.grpHom t : d.ambientˣ) * (hΦ.grpHom h : d.ambientˣ) := by
    have : c * ((hΦ.grpHom h : d.ambientˣ) * (hΦ.grpHom t : d.ambientˣ)) =
        c * ((hΦ.grpHom t : d.ambientˣ) * (hΦ.grpHom h : d.ambientˣ)) := by
      rw [← mul_assoc, ← mul_assoc, hct, mul_assoc (hΦ.grpHom t : d.ambientˣ)]
      exact h1
    exact mul_left_cancel this
  refine Units.ext (hΦ.injective ?_)
  rw [Units.val_mul, Units.val_mul, map_mul, map_mul]
  exact congrArg Units.val h2

/-- `C ⊆ M_{ι t}`. -/
theorem glPart_le_grpCentralizer (hΦ : L.IsLeviMap Φ) (t : ↥d'.G) :
    L.glPart ≤ grpCentralizer L.Mamb (hΦ.grpHom t : d.ambientˣ) := fun _ hc =>
  Subgroup.mem_inf.mpr ⟨L.glPart_le hc, Subgroup.mem_centralizer_singleton_iff.mpr
    (Units.ext (hΦ.commute_of_mem_glPart hc _).eq)⟩

/-- `ι(G̃_t) ⊆ M_{ι t}`. -/
theorem grpHom_mem_grpCentralizer (hΦ : L.IsLeviMap Φ) (t : ↥d'.G) {h : ↥d'.G}
    (hh : (h : d'.ambientˣ) ∈ grpCentralizer d'.G (t : d'.ambientˣ)) :
    (hΦ.grpHom h : d.ambientˣ) ∈ grpCentralizer L.Mamb (hΦ.grpHom t : d.ambientˣ) := by
  refine Subgroup.mem_inf.mpr ⟨(hΦ.grpHom h).2, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
  have := Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_inf.mp hh).2
  exact (map_mul (Units.map Φ.toMonoidHom) _ _).symm.trans
    ((congrArg (Units.map Φ.toMonoidHom) this).trans (map_mul (Units.map Φ.toMonoidHom) _ _))

end IsLeviMap

end FlagLeviDatum

end GGPData

end GSpinGGP
