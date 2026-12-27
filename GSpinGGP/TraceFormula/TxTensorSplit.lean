/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.SetAtoms
import GSpinGGP.TraceFormula.LieQCScale
import GSpinGGP.TraceFormula.TxExpDomain
import GSpinGGP.TraceFormula.TxHarmonic
import GSpinGGP.TraceFormula.TxTensorSplitLocal

/-!
# Splitting a quasi-character into products on `Ω_x`

Let `x ∈ GSpin(W)(F)` be semisimple with `W'_x` nondegenerate, `d' = d.restrictFix x hx`, and let
`Ω_x = Ω' × (Ω'' × Ω'')` be a small product good domain at `diag x` with `Ω'' = x exp(ω'')`.  For
`θ ∈ QC d χ` the descent `θ_x = (η_x^G)^{1/2} θ` (`descendCentProd`) is on `Ω_x` a finite sum

  `θ_x(g', x e^{Y₁}, x e^{Y₂}) = ∑_i θ'_i(g') b_i(Y₁) c_i(Y₂)`

with `θ'_i` quasi-characters of `G'_x(F)` and `b_i`, `c_i` quasi-characters of `𝔱_x` supported in
`ω''` (Beuzart-Plessis, Astérisque 418, Prop. 4.4.1(v), pp. 91–92, printed for `F = ℝ`; used in the
proof of Prop. 11.6.1, pp. 250–252, and of Thesis Prop. 12.3.1).

* `exists_nhds_tensor_split_centProd`: the splitting at all regular points.
* `exists_tensor_split_ell`: the same at elliptic regular points.

`Ω'` and `Ω''` are compact modulo conjugation, so finitely many of the neighbourhoods of
`exists_local_tensor_split_centProd` cover `Ω_x`.  The atoms of these finitely many sets, in each
variable, are open, closed and invariant, and a product of three atoms meeting `Ω_x` lies in one of
the neighbourhoods.  Cutting the slices of `θ_x` by the atoms gives the `θ'_i`, `b_i`, `c_i`.
-/

noncomputable section

open CliffordAlgebra Filter Topology
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

local notation "d'" => d.restrictFix x hx

/-- **Linear combinations of `T_x`-slices of `θ_x`, cut by `ω_B`**: for `B = x exp(ω_B)` small, a
finite combination of slices of `θ_x` in one of the two `T_x`-variables, transported to `ω_B`, is a
quasi-character of `𝔱_x`, and translation by `r · 1`, `r ∈ U_C`, multiplies it by the value of `χ⁻¹`
at the central element `(u(e^r), v(e^r))` by which `e^r` acts on that variable. -/
private theorem exists_nhds_sum_descendTx_slice
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    ∃ ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW), ∀ {C : Subgroup Fˣ} {B : Set ↥(d.torusOf x)}
      {ω_B : Set (CliffordAlgebra d.QW)} {U_C : Set F}, d.IsTxExpDomain x ω₀ C B ω_B U_C →
      ∀ {χ : CentralCharOn d} {θ : ↥d.G → ℂ}, θ ∈ QC d χ →
      ∀ {S : Type} (σ : Finset S) (β : S → ℂ)
        (p : S → ↥(d.torusOf x) → ↥(d').G × (↥(d.torusOf x) × ↥(d.torusOf x))) (u v : Fˣ → Fˣ),
        (∀ a, d.IsTxSlot hx (p a)) →
        (∀ a, ∀ t ∈ B, d.IsCentGood hx (p a t) ∧
          descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
            ((d.centProd hx (p a t) : ↥d.G) : d.ambientˣ) ≠ 0) →
        (∀ a c t, d.centProd hx (p a (d.txScalar x c * t)) =
          d.scalarPair (u c) (v c) * d.centProd hx (p a t)) →
        (∀ ψ : NontrivialAddChar F,
          IsLieQuasiCharacter (d.txAmb x) (d.lieTx x) (cliffTraceBilin d.QW) ψ
            fun Y => ∑ a ∈ σ, β a * d.descendTx x ω_B (fun t =>
              d.descendCentProd hx θ (p a t).1 (p a t).2.1 (p a t).2.2) Y) ∧
        ∀ r ∈ U_C, ∀ c : Fˣ, (c : F) = expA F r → ∀ Y : ↥(d.lieTx x),
          IsRegularSS (d.lieTx x) (Y : CliffordAlgebra d.QW) →
          ∑ a ∈ σ, β a * d.descendTx x ω_B (fun t =>
              d.descendCentProd hx θ (p a t).1 (p a t).2.1 (p a t).2.2)
              (Y + ⟨algebraMap F (CliffordAlgebra d.QW) r, d.algebraMap_mem_lieTx r⟩) =
            (((χ.toHom ⟨d.scalarPair (u c) (v c), d.scalarPair_mem_AG _ _⟩)⁻¹ : Circle) : ℂ) *
              ∑ a ∈ σ, β a * d.descendTx x ω_B (fun t =>
                d.descendCentProd hx θ (p a t).1 (p a t).2.1 (p a t).2.2) Y := by
  obtain ⟨ω₁, hω₁, hslice⟩ := slice_isLieQuasiCharacter (hx := hx) hxss
  obtain ⟨ω₂, hω₂, hchart⟩ := d.exists_nhds_mul_expA_conj_tx hxss
  refine ⟨ω₁ ∩ ω₂, inter_mem hω₁ hω₂, fun {C B ω_B U_C} hE {χ θ} hθ {S} σ β p u v hp hgood hpc =>
    ⟨fun ψ => ?_, fun r hr c hc Y hY => ?_⟩⟩
  · have hN : d.IsTxNbhd x ω₁ ω_B := ⟨hE.isTxNbhd.isOpen, hE.isTxNbhd.isClosed,
      hE.isTxNbhd.conj_mem, fun Y hY =>
        let ⟨s, Z, hZ, h⟩ := hE.isTxNbhd.small Y hY; ⟨s, Z, hZ.1, h⟩⟩
    have h := IsLieQuasiCharacter.finsetSum σ fun a _ =>
      (hslice ω_B hN ψ (hθ.1 ψ) (hp a) (isSliceWeight_sqrt_descentJac hxss) fun t Y hY ht => by
        obtain ⟨t', ht', hte⟩ := hE.exp_mem _ hY
        exact ht.eq hte ▸ hgood a t' ht').const_mul (β a)
    convert h using 1
    funext Y
    rw [Finset.sum_apply]
    rfl
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_left_comm]
    refine congrArg (β a * ·) (slice_add_algebraMap hxss hθ (U := U_C)
      (fun r hr Y => hE.add_mem_iff r hr Y) (hp a) (isSliceWeight_sqrt_descentJac hxss)
      (hpc a c) (fun Y hY => ?_) hr hc hY (hE.exp_add r hr Y))
    obtain ⟨s, Z, hZ, hYZ⟩ := hE.isTxNbhd.small Y hY
    obtain ⟨t, ht, hcomm, hss, hfix, -⟩ := hchart Y Y.property ⟨s, Z, hZ.2, hYZ⟩
    obtain ⟨t', ht', hte⟩ := hE.exp_mem _ hY
    exact ⟨t, ht, hfix, hcomm, hss, (hgood a t (IsTxExp.eq ht hte ▸ ht')).1⟩

/-- **Splitting of `θ_x = (η_x^G)^{1/2} θ` on a small product good domain.**  There are
neighbourhoods `M`, `M''`, `ω₀` of `diag x`, `x`, `0`, depending only on `d` and `x`, such that for
every product good domain `(Ω', Ω'')` inside `M`, `M''` with scalar group `C`
(`IsDiagProductDomain`, `IsDiagScalarDomain`), every presentation `Ω'' = x exp(ω'')`,
`C = exp(U_C)` with `ω'' ⊆ ω₀^{T_x(F)}` (`IsTxExpDomain`) and every `θ ∈ QC d χ`, there are finitely
many `θ'_i`, `b_i`, `c_i` with

* `θ'_i ∈ QC d' χ'`, zero off `A_{G'_x}(F) · Ω'`;
* `b_i`, `c_i` quasi-characters of `𝔱_x`, zero off `ω''`;
* `b_i(Y + r · 1) = χ_W(e^r)⁻¹ b_i(Y)` and `c_i(Y + r · 1) = χ_V(e^r)⁻¹ c_i(Y)` for all `r ∈ U_C`
  and `Y` regular;
* `θ_x(g', t₁, t₂) = ∑_i θ'_i(g') b_i(Y₁) c_i(Y₂)` for `g' ∈ A_{G'_x}(F) · Ω'` and
  `t_j = x e^{Y_j}`, `Y_j ∈ ω''`, all regular.

Such domains exist inside any neighbourhoods, with `0 ∈ ω''`
(`exists_isDiagProductDomain_isTxExpDomain`).

Non-archimedean.  Real counterpart: Beuzart-Plessis, Astérisque 418, Prop. 4.4.1(v), pp. 91–92,
`QC(Ω₁ × Ω₂) ≃ QC(Ω₁) ⊗̂ QC(Ω₂)`.  There the tensor product is completed, so `θ_x` is a limit of
finite sums, and continuity of the two sides of the trace formula on `QC` is needed besides; there is
no compact open group `C`. -/
theorem exists_nhds_tensor_split_centProd
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hW' : ¬ IsHypPlane (d').QW) (hV' : ¬ IsHypPlane (d').QV) :
    ∃ M ∈ 𝓝 (d.diag x), ∃ M'' ∈ 𝓝 (⟨x, d.self_mem_torusOf x⟩ : ↥(d.torusOf x)),
      ∃ ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW),
      ∀ {M' : Set ↥(d').G} {C : Subgroup Fˣ} {Ω' : Set ↥(d').G} {Ω'' : Set ↥(d.torusOf x)}
        {ω'' : Set (CliffordAlgebra d.QW)} {U_C : Set F},
        d.IsDiagProductDomain hx M M' M'' Ω' Ω'' → d.IsDiagScalarDomain hx C Ω' Ω'' →
        d.IsTxExpDomain x ω₀ C Ω'' ω'' U_C →
        ∀ {χ : CentralCharOn d} {θ : ↥d.G → ℂ}, θ ∈ QC d χ →
        ∃ (n : ℕ) (θ' : Fin n → ↥(d').G → ℂ) (b c : Fin n → ↥(d.lieTx x) → ℂ),
          (∀ i, θ' i ∈ QC (d') (χ.restrictFix hx hW' hV') ∧
            ∀ g' ∉ ((d').AG : Set ↥(d').G) * Ω', θ' i g' = 0) ∧
          (∀ i (ψ : NontrivialAddChar F),
            IsLieQuasiCharacter (d.txAmb x) (d.lieTx x) (cliffTraceBilin d.QW) ψ (b i) ∧
            IsLieQuasiCharacter (d.txAmb x) (d.lieTx x) (cliffTraceBilin d.QW) ψ (c i)) ∧
          (∀ i (Y : ↥(d.lieTx x)), (Y : CliffordAlgebra d.QW) ∉ ω'' → b i Y = 0 ∧ c i Y = 0) ∧
          (∀ i, ∀ r ∈ U_C, ∀ c₀ ∈ C, (c₀ : F) = expA F r →
            ∀ Y : ↥(d.lieTx x), IsRegularSS (d.lieTx x) (Y : CliffordAlgebra d.QW) →
              b i (Y + ⟨algebraMap F (CliffordAlgebra d.QW) r, d.algebraMap_mem_lieTx r⟩) =
                (((χ.chiW c₀)⁻¹ : Circle) : ℂ) * b i Y ∧
              c i (Y + ⟨algebraMap F (CliffordAlgebra d.QW) r, d.algebraMap_mem_lieTx r⟩) =
                (((χ.chiV c₀)⁻¹ : Circle) : ℂ) * c i Y) ∧
          ∀ (g' : ↥(d').G) (Y₁ Y₂ : ↥(d.lieTx x)) (t₁ t₂ : ↥(d.torusOf x)),
            g' ∈ regularSet (d').G (d').lie → g' ∈ ((d').AG : Set ↥(d').G) * Ω' →
            (Y₁ : CliffordAlgebra d.QW) ∈ ω'' → (Y₂ : CliffordAlgebra d.QW) ∈ ω'' →
            d.IsTxExp x t₁ Y₁ → d.IsTxExp x t₂ Y₂ →
            d.txAmbEquiv x t₁ ∈ regularSet (d.txAmb x) (d.lieTx x) →
            d.txAmbEquiv x t₂ ∈ regularSet (d.txAmb x) (d.lieTx x) →
            d.descendCentProd hx θ g' t₁ t₂ = ∑ i, θ' i g' * b i Y₁ * c i Y₂ := by
  classical
  obtain ⟨M, hM, M'', hM'', hdom⟩ :=
    d.exists_nhds_isDiagProductDomain_hcent_ambient hx hxss hW' hV'
  obtain ⟨ω₀, hω₀, hsum⟩ := d.exists_nhds_sum_descendTx_slice hx hxss
  refine ⟨M, hM, M'', hM'', ω₀, hω₀, fun {M' C Ω' Ω'' ω'' U_C} hP hC hE {χ θ} hθ => ?_⟩
  obtain ⟨hfix, hcent⟩ := hdom M' Ω' Ω'' hP
  have hgood : ∀ g' ∈ ((d').AG : Set ↥(d').G) * Ω', ∀ t₁ ∈ Ω'', ∀ t₂ ∈ Ω'',
      d.IsCentGood hx (g', (t₁, t₂)) ∧ descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
        ((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ) ≠ 0 := fun g' hg' t₁ ht₁ t₂ ht₂ =>
    ⟨d.isCentGood_of_commute hx (hcent g' hg' t₁ ht₁ t₂ ht₂).1, (hcent g' hg' t₁ ht₁ t₂ ht₂).2⟩
  -- Step 1: finitely many of the local neighbourhoods cover `K' × K'' × K''`
  obtain ⟨K', hK'Ω, hK', hK'conj⟩ := hP.exists_isCompact_left
  obtain ⟨K'', hK''Ω, hK'', hK''conj⟩ := hP.exists_isCompact_right
  choose A U₁ U₂ hA hAΩ hkA hU₁ hU₁Ω hkU₁ hU₂ hU₂Ω hkU₂ n t₁₀ t₂₀ σ₁ β₁ t₂₁ σ₂ β₂ hsplit using
    fun p : ↥(K' ×ˢ (K'' ×ˢ K'')) => d.exists_local_tensor_split_centProd hx hxss hW' hV' hθ hP hC
      hfix hcent (hK'Ω p.property.1) (hK''Ω p.property.2.1) (hK''Ω p.property.2.2)
  obtain ⟨u, hu⟩ := (hK'.prod (hK''.prod hK'')).elim_finite_subcover
    (fun p => A p ×ˢ (U₁ p ×ˢ U₂ p))
    (fun p => (hA p).1.prod ((hU₁ p).isOpen.prod (hU₂ p).isOpen))
    fun p hp => Set.mem_iUnion.2 ⟨⟨p, hp⟩, hkA ⟨p, hp⟩, hkU₁ ⟨p, hp⟩, hkU₂ ⟨p, hp⟩⟩
  -- by invariance they cover `A_{G'_x} Ω' × Ω'' × Ω''`
  have hcov : ∀ g' ∈ ((d').AG : Set ↥(d').G) * Ω', ∀ t₁ ∈ Ω'', ∀ t₂ ∈ Ω'',
      ∃ m : ↥u, g' ∈ A m ∧ t₁ ∈ U₁ m ∧ t₂ ∈ U₂ m := by
    rintro _ ⟨a, ha, w, hw, rfl⟩ t₁ ht₁ t₂ ht₂
    obtain ⟨g, k, hk, rfl⟩ := hK'conj w hw
    obtain ⟨l₁, k₁, hk₁, rfl⟩ := hK''conj t₁ ht₁
    obtain ⟨l₂, k₂, hk₂, rfl⟩ := hK''conj t₂ ht₂
    obtain ⟨m, hm, h1, h2, h3⟩ := Set.mem_iUnion₂.1 (hu (Set.mk_mem_prod hk
      (Set.mk_mem_prod hk₁ hk₂)))
    exact ⟨⟨m, hm⟩, (hA m).2.2.2 ⟨a, ha⟩ _ ((hA m).2.2.1 g k h1), (hU₁ m).conj_mem l₁ k₁ h2,
      (hU₂ m).conj_mem l₂ k₂ h3⟩
  -- Step 2: the atoms in each variable
  let A' : (↥u → Bool) → Set ↥(d').G := fun s => ⋂ m : ↥u, if s m then A m else (A m)ᶜ
  let B₁ : (↥u → Bool) → Set ↥(d.torusOf x) := fun s => ⋂ m : ↥u, if s m then U₁ m else (U₁ m)ᶜ
  let B₂ : (↥u → Bool) → Set ↥(d.torusOf x) := fun s => ⋂ m : ↥u, if s m then U₂ m else (U₂ m)ᶜ
  have hA' : ∀ s, IsInvariantClopen (d') (A' s) := iInter_ite_compl_of_forall
    (fun _ hf => IsInvariantClopen.iInter (d') hf) (fun m => (hA m).compl) fun m => hA m
  have hB₁ : ∀ s, d.IsTxClopen C (B₁ s) := iInter_ite_compl_of_forall
    (fun _ hf => IsTxClopen.iInter hf) (fun m => (hU₁ m).compl) fun m => hU₁ m
  have hB₂ : ∀ s, d.IsTxClopen C (B₂ s) := iInter_ite_compl_of_forall
    (fun _ hf => IsTxClopen.iInter hf) (fun m => (hU₂ m).compl) fun m => hU₂ m
  -- triples of atoms contained in one neighbourhood `m`
  let Q := {q : (↥u → Bool) × (↥u → Bool) × (↥u → Bool) //
    ∃ m, q.1 m = true ∧ q.2.1 m = true ∧ q.2.2 m = true}
  choose m hm₀ hm₁ hm₂ using fun q : Q => q.property
  have hsubatom : ∀ {X : Type} (V : ↥u → Set X) (s : ↥u → Bool) (i : ↥u), s i = true →
      (⋂ m : ↥u, if s m then V m else (V m)ᶜ) ⊆ V i := fun V s i hi y hy => by
    have := Set.mem_iInter.1 hy i
    rwa [ite_eq_left hi] at this
  have hAm : ∀ q : Q, A' q.1.1 ⊆ A (m q) := fun q => hsubatom (fun i => A i) _ _ (hm₀ q)
  have hB₁m : ∀ q : Q, B₁ q.1.2.1 ⊆ U₁ (m q) := fun q => hsubatom (fun i => U₁ i) _ _ (hm₁ q)
  have hB₂m : ∀ q : Q, B₂ q.1.2.2 ⊆ U₂ (m q) := fun q => hsubatom (fun i => U₂ i) _ _ (hm₂ q)
  -- the exponential presentations of the atoms in `Ω''`
  let ω_ : Set ↥(d.torusOf x) → Set (CliffordAlgebra d.QW) :=
    fun B => {Y | Y ∈ ω'' ∧ ∃ t ∈ B, d.IsTxExp x t Y}
  have hE₁ := fun q : Q => hE.preimage_tx ((hB₁m q).trans (hU₁Ω _)) (hB₁ _).isOpen (hB₁ _).isClosed
    (hB₁ _).conj_mem (hB₁ _).txScalar_mul_mem
  have hE₂ := fun q : Q => hE.preimage_tx ((hB₂m q).trans (hU₂Ω _)) (hB₂ _).isOpen (hB₂ _).isClosed
    (hB₂ _).conj_mem (hB₂ _).txScalar_mul_mem
  have hzero : ∀ B f {Y : ↥(d.lieTx x)}, (Y : CliffordAlgebra d.QW) ∉ ω'' →
      d.descendTx x (ω_ B) f Y = 0 := fun B f Y hY => d.descendTx_of_notMem _ fun h => hY h.1
  -- Step 3: the functions
  let ι := Σ q : Q, Fin (n (m q))
  let θ' : ι → ↥(d').G → ℂ := fun i => (A' i.1.1.1).indicator fun g' =>
    d.descendCentProd hx θ g' (t₁₀ (m i.1) i.2) (t₂₀ (m i.1) i.2)
  let b : ι → ↥(d.lieTx x) → ℂ := fun i Y => ∑ a ∈ σ₁ (m i.1) i.2, β₁ (m i.1) i.2 a *
    d.descendTx x (ω_ (B₁ i.1.1.2.1)) (fun t => d.descendCentProd hx θ a t (t₂₁ (m i.1) i.2)) Y
  let c : ι → ↥(d.lieTx x) → ℂ := fun i Y => ∑ p ∈ σ₂ (m i.1) i.2, β₂ (m i.1) i.2 p *
    d.descendTx x (ω_ (B₂ i.1.1.2.2)) (fun t => d.descendCentProd hx θ p.1 p.2 t) Y
  have hb := fun i : ι => hsum (hE₁ i.1).1 hθ (σ₁ (m i.1) i.2) (β₁ (m i.1) i.2)
    (fun a t => (a.val, (t, (t₂₁ (m i.1) i.2).val))) (fun c => c) (fun _ => 1)
    (fun a => .fst a.property.2 (hfix _ (hU₂Ω _ (t₂₁ (m i.1) i.2).property.1))
      (t₂₁ (m i.1) i.2).property.2)
    (fun a t ht => hgood _ (hAΩ _ a.property.1) _ (hU₁Ω _ (hB₁m _ ht)) _
      (hU₂Ω _ (t₂₁ (m i.1) i.2).property.1))
    fun a c t => (centProd_txScalar_mul c _ _ _).1
  have hc := fun i : ι => hsum (hE₂ i.1).1 hθ (σ₂ (m i.1) i.2) (β₂ (m i.1) i.2)
    (fun p t => (p.1.val, (p.2.val, t))) (fun _ => 1) (fun c => c)
    (fun p => .snd p.1.property.2 (hfix _ (hU₁Ω _ p.2.property.1)) p.2.property.2)
    (fun p t ht => hgood _ (hAΩ _ p.1.property.1) _ (hU₁Ω _ p.2.property.1) _
      (hU₂Ω _ (hB₂m _ ht)))
    fun p c t => (centProd_txScalar_mul c _ _ _).2
  let _ : Fintype Q := Fintype.ofFinite _
  let _ : Fintype ι := inferInstanceAs (Fintype (Σ q : Q, Fin (n (m q))))
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => θ' (e.symm i), fun i => b (e.symm i), fun i => c (e.symm i),
    fun i => ⟨?_, fun g' hg' => Set.indicator_of_notMem
      (fun h => hg' (hAΩ _ (hAm _ h))) _⟩,
    fun i ψ => ⟨(hb _).1 ψ, (hc _).1 ψ⟩,
    fun i Y hY => ⟨Finset.sum_eq_zero fun a _ => ?_, Finset.sum_eq_zero fun p _ => ?_⟩,
    fun i r hr c₀ _ hcr Y hYr => ⟨(hb _).2 r hr c₀ hcr Y hYr, (hc _).2 r hr c₀ hcr Y hYr⟩,
    fun g' Y₁ Y₂ t₁ t₂ hg' hg'Ω hY₁ hY₂ ht₁ ht₂ hr₁ hr₂ => ?_⟩
  · have h₁ := (t₁₀ (m (e.symm i).1) (e.symm i).2).property
    have h₂ := (t₂₀ (m (e.symm i).1) (e.symm i).2).property
    exact d.sliceFst_mul_sqrt_descentJac_mem_QC hx hxss hW' hV' hθ (hA' _)
      (hfix _ (hU₁Ω _ h₁.1)) (hfix _ (hU₂Ω _ h₂.1)) h₁.2 h₂.2
      (fun g' hg' => (hgood g' (hAΩ _ (hAm _ hg')) _ (hU₁Ω _ h₁.1) _ (hU₂Ω _ h₂.1)).1)
      fun g' hg' => (hgood g' (hAΩ _ (hAm _ hg')) _ (hU₁Ω _ h₁.1) _ (hU₂Ω _ h₂.1)).2
  · rw [hzero _ _ hY, mul_zero]
  · rw [hzero _ _ hY, mul_zero]
  -- Step 4: only the triple of atoms containing `(g', t₁, t₂)` contributes
  refine Eq.trans ?_ (e.symm.sum_comp fun i => θ' i g' * b i Y₁ * c i Y₂).symm
  have mem_Ω : ∀ {Y : ↥(d.lieTx x)} {t}, (Y : CliffordAlgebra d.QW) ∈ ω'' → d.IsTxExp x t Y →
      t ∈ Ω'' := fun {Y t} hY ht => by
    obtain ⟨t', ht', h⟩ := hE.exp_mem _ hY
    exact ht.eq h ▸ ht'
  obtain ⟨m₀, h₀, h₁, h₂⟩ := hcov g' hg'Ω t₁ (mem_Ω hY₁ ht₁) t₂ (mem_Ω hY₂ ht₂)
  let q₀ : Q := ⟨(fun i => decide (g' ∈ A i), fun i => decide (t₁ ∈ U₁ i),
    fun i => decide (t₂ ∈ U₂ i)), m₀, decide_eq_true h₀, decide_eq_true h₁, decide_eq_true h₂⟩
  have hgA : g' ∈ A' q₀.1.1 := (mem_iInter_ite_compl_iff _ _ _).2 rfl
  have htB₁ : t₁ ∈ B₁ q₀.1.2.1 := (mem_iInter_ite_compl_iff _ _ _).2 rfl
  have htB₂ : t₂ ∈ B₂ q₀.1.2.2 := (mem_iInter_ite_compl_iff _ _ _).2 rfl
  rw [Fintype.sum_sigma, Finset.sum_eq_single q₀ ?_ fun h => absurd (Finset.mem_univ _) h]
  · refine (hsplit (m q₀) ⟨g', hAm q₀ hgA, hg'⟩ ⟨t₁, hB₁m q₀ htB₁, hr₁⟩
      ⟨t₂, hB₂m q₀ htB₂, hr₂⟩).trans (Finset.sum_congr rfl fun i _ => ?_)
    have hY₁B : (Y₁ : CliffordAlgebra d.QW) ∈ ω_ (B₁ q₀.1.2.1) := ⟨hY₁, t₁, htB₁, ht₁⟩
    have hY₂B : (Y₂ : CliffordAlgebra d.QW) ∈ ω_ (B₂ q₀.1.2.2) := ⟨hY₂, t₂, htB₂, ht₂⟩
    simp only [θ', b, c, Set.indicator_of_mem hgA, d.descendTx_eq _ hY₁B ht₁,
      d.descendTx_eq _ hY₂B ht₂]
  · refine fun q _ hq => Finset.sum_eq_zero fun i _ => ?_
    by_cases h0 : g' ∈ A' q.1.1
    · by_cases h1 : t₁ ∈ B₁ q.1.2.1
      · have h2 : t₂ ∉ B₂ q.1.2.2 := fun h2 => hq (Subtype.ext (Prod.ext
          ((mem_iInter_ite_compl_iff _ _ _).1 h0) (Prod.ext
            ((mem_iInter_ite_compl_iff _ _ _).1 h1) ((mem_iInter_ite_compl_iff _ _ _).1 h2))))
        have hY : (Y₂ : CliffordAlgebra d.QW) ∉ ω_ (B₂ q.1.2.2) :=
          mt ((hE₂ q).2 _ hY₂ t₂ ht₂).1 h2
        simp only [c, d.descendTx_of_notMem _ hY, mul_zero, Finset.sum_const_zero]
      · have hY : (Y₁ : CliffordAlgebra d.QW) ∉ ω_ (B₁ q.1.2.1) :=
          mt ((hE₁ q).2 _ hY₁ t₁ ht₁).1 h1
        simp only [b, d.descendTx_of_notMem _ hY, mul_zero, Finset.sum_const_zero, zero_mul]
    · simp only [θ', Set.indicator_of_notMem h0, zero_mul]

/-- **The splitting at elliptic regular points**: `exists_nhds_tensor_split_centProd` for
`g' ∈ G'_x(F)_ell`, `t_j ∈ T_x(F)_ell` (`ellRegSet`, `txEllRegSet`), the points over which the
geometric side of the trace formula is integrated, with `θ_x = (η_x^G)^{1/2} θ` written out.

Non-archimedean, with the real counterpart named at `exists_nhds_tensor_split_centProd`. -/
theorem exists_tensor_split_ell
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hW' : ¬ IsHypPlane (d').QW) (hV' : ¬ IsHypPlane (d').QV) :
    ∃ M ∈ 𝓝 (d.diag x), ∃ M'' ∈ 𝓝 (⟨x, d.self_mem_torusOf x⟩ : ↥(d.torusOf x)),
      ∃ ω₀ ∈ 𝓝 (0 : CliffordAlgebra d.QW),
      ∀ {M' : Set ↥(d').G} {C : Subgroup Fˣ} {Ω' : Set ↥(d').G} {Ω'' : Set ↥(d.torusOf x)}
        {ω'' : Set (CliffordAlgebra d.QW)} {U_C : Set F},
        d.IsDiagProductDomain hx M M' M'' Ω' Ω'' → d.IsDiagScalarDomain hx C Ω' Ω'' →
        d.IsTxExpDomain x ω₀ C Ω'' ω'' U_C →
        ∀ {χ : CentralCharOn d} {θ : ↥d.G → ℂ}, θ ∈ QC d χ →
        ∃ (n : ℕ) (θ' : Fin n → ↥(d').G → ℂ) (b c : Fin n → ↥(d.lieTx x) → ℂ),
          (∀ i, θ' i ∈ QC (d') (χ.restrictFix hx hW' hV') ∧
            ∀ g' ∉ ((d').AG : Set ↥(d').G) * Ω', θ' i g' = 0) ∧
          (∀ i (ψ : NontrivialAddChar F),
            IsLieQuasiCharacter (d.txAmb x) (d.lieTx x) (cliffTraceBilin d.QW) ψ (b i) ∧
            IsLieQuasiCharacter (d.txAmb x) (d.lieTx x) (cliffTraceBilin d.QW) ψ (c i)) ∧
          (∀ i (Y : ↥(d.lieTx x)), (Y : CliffordAlgebra d.QW) ∉ ω'' → b i Y = 0 ∧ c i Y = 0) ∧
          (∀ i, ∀ r ∈ U_C, ∀ c₀ ∈ C, (c₀ : F) = expA F r →
            ∀ Y : ↥(d.lieTx x), IsRegularSS (d.lieTx x) (Y : CliffordAlgebra d.QW) →
              b i (Y + ⟨algebraMap F (CliffordAlgebra d.QW) r, d.algebraMap_mem_lieTx r⟩) =
                (((χ.chiW c₀)⁻¹ : Circle) : ℂ) * b i Y ∧
              c i (Y + ⟨algebraMap F (CliffordAlgebra d.QW) r, d.algebraMap_mem_lieTx r⟩) =
                (((χ.chiV c₀)⁻¹ : Circle) : ℂ) * c i Y) ∧
          ∀ (g' : ↥(d').G) (Y₁ Y₂ : ↥(d.lieTx x)) (t₁ t₂ : ↥(d.torusOf x)),
            g' ∈ (d').ellRegSet → g' ∈ ((d').AG : Set ↥(d').G) * Ω' →
            (Y₁ : CliffordAlgebra d.QW) ∈ ω'' → (Y₂ : CliffordAlgebra d.QW) ∈ ω'' →
            d.IsTxExp x t₁ Y₁ → d.IsTxExp x t₂ Y₂ →
            t₁ ∈ d.txEllRegSet x →
            t₂ ∈ d.txEllRegSet x →
            (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
                ((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ)) : ℂ) *
              θ (d.centProd hx (g', (t₁, t₂))) = ∑ i, θ' i g' * b i Y₁ * c i Y₂ := by
  obtain ⟨M, hM, M'', hM'', ω₀, hω₀, h⟩ := d.exists_nhds_tensor_split_centProd hx hxss hW' hV'
  refine ⟨M, hM, M'', hM'', ω₀, hω₀, fun hP hC hE _ _ hθ => ?_⟩
  obtain ⟨n, θ', b, c, h₁, h₂, h₃, h₄, h₅⟩ := h hP hC hE hθ
  exact ⟨n, θ', b, c, h₁, h₂, h₃, h₄, fun g' Y₁ Y₂ t₁ t₂ hg' hg'Ω hY₁ hY₂ ht₁ ht₂ hr₁ hr₂ =>
    h₅ g' Y₁ Y₂ t₁ t₂ ((d').ellRegSet_subset_regularSet hg') hg'Ω hY₁ hY₂ ht₁ ht₂ hr₁.1 hr₂.1⟩

end GGPData

end GSpinGGP
