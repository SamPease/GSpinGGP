/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LatticeCharacter
import GSpinGGP.GGP.OrbitShift
import GSpinGGP.GGP.TemperedInduction

/-!
# The Plancherel decomposition with a fixed central character

`χ` is a unitary character of `A_G(F)`.  Every `f ∈ 𝒞(A_G(F)\G(F), χ⁻¹)` is a finite sum of wave
packets `∫_{chiTorus} μ(ν) Trace(π_ν(g⁻¹) T_ν) dν` over the slices, in the orbits of
square-integrable representations, of the `π_ν = i_P^G(σ_{iν})` with central character `χ`; the
operator of `f` on `π_ν` is `T_ν`, and it is `0` on the orbits that do not occur in the sum.  This
is the matrix Paley-Wiener theorem (Beuzart-Plessis, Astérisque 418, Theorem 2.6.1, p. 53; Thesis
§2.6) for functions with a central character.

* `HasWeakOpChi m π f S`: `π(f) = ∫_{A_G(F)\G(F)} f(g) π(g) dm(g)` is `S`, in the sense of
  coefficients of smooth vectors; `opOfChi m π f` is this operator.  The operator of
  `g ↦ f(x⁻¹ g y)` is `π(x) π(f) π(y)⁻¹` (`HasWeakOpChi.translate`,
  `opOfChi_translate`).
* `ChiPlancherel χ m`: a system of representatives of the orbits that contain representations with
  central character `χ`, each with a base point that has central character `χ`, and the
  decomposition.
* `nonempty_chiPlancherel`: it exists.
* `ChiPlancherel.hasWeakOpChi_sum`: the operators of a finite sum of wave packets, and
  `ChiPlancherel.exists_eq_sum_opOfChi`: the decomposition of `f`, with the operators of `f`.

**Proof.**  `f = P_χ f₀` with `f₀ ∈ 𝒞(G(F))` (`exists_chiProj_eq`), and `f₀` is a finite sum of wave
packets (`waldspurger2003_plancherel`).  Let `η` be the central character of `i_P^G(σ)` on
`A_G(F)`.
* If `η(a) ≠ χ(a)` for some `a` with `H_M(a) = 0`, then no `π_ν ≠ 0` has central character `χ`,
  and `P_χ` of a wave packet on this orbit is `0` (`ParIndData.chiProj_wavePacket_eq_zero`).
* Otherwise `χ η⁻¹` is a character of the lattice `H_M(A_G(F))`, so it is
  `a ↦ e^{i⟨ν₀, H_M(a)⟩}` for some `ν₀` (`AddMonoidHom.exists_circleExp_eq`), and `π_{ν₀}` has
  central character `χ`
  (`ParIndData.exists_hasCentralChar_or`).  With the base point moved to `σ_{iν₀}`
  (`OrbitDatum.shift`), `P_χ` of a wave packet is a wave packet over the slice
  (`ParIndData.exists_chiProj_wavePacket_eq`).

The slice `ReducedLeviDatum.chiSlice` may have several connected components modulo `𝒜^∨_{M,F}`; the
statements are about the whole slice.

**Three cases.**  `F` is non-archimedean, as in `waldspurger2003_plancherel` and in the definition
of the measure space `GmodAG`.  The definitions of `HasWeakOpChi` and `opOfChi` are those for the
three fields: smooth vectors are `localSmoothVectors`.  Over `ℝ` and `ℂ`, `H_M(A_G(F)) = a_G` and
the slice is `(a_M^G)^*`; the sum over the orbits is infinite, and the sections satisfy the
conditions of Beuzart-Plessis, Theorem 2.6.1 (see `GSpinGGP/Literature/Plancherel.lean`).
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ContDiff

namespace GSpinGGP

/-! ## 1. Operators of functions on `A_G(F)\G(F)` -/

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- **`π(f) = S`, weakly, for `f` on `A_G(F)\G(F)`**: for smooth vectors `v`, `w` of `π` the
integral `∫_{A_G(F)\G(F)} f(g) ⟨w, π(g) v⟩ dm(g)` converges absolutely and is `⟨w, S v⟩`.  Here `π`
has a central character `χ` on `A_G(F)` and `f(a g) = χ(a)⁻¹ f(g)`, so that the integrand is a
function on `A_G(F)\G(F)`; it is read off at representatives.  The analogue on `G(F)` is
`HasWeakOp`. -/
def HasWeakOpChi (m : Measure d.GmodAG) (π : UnitaryRep ↥d.G) (f : ↥d.G → ℂ)
    (S : π.H →L[ℂ] π.H) : Prop :=
  ∀ v ∈ localSmoothVectors F π, ∀ w ∈ localSmoothVectors F π,
    Integrable (fun q : d.GmodAG => f (Quotient.out q) * ⟪w, π.ρ (Quotient.out q) v⟫_ℂ) m ∧
    ∫ q : d.GmodAG, f (Quotient.out q) * ⟪w, π.ρ (Quotient.out q) v⟫_ℂ ∂m = ⟪w, S v⟫_ℂ

open scoped Classical in
/-- **The operator `π(f) = ∫_{A_G(F)\G(F)} f(g) π(g) dm(g)`**, in the sense of `HasWeakOpChi`; it is
`0` if there is no such bounded operator. -/
def opOfChi (m : Measure d.GmodAG) (π : UnitaryRep ↥d.G) (f : ↥d.G → ℂ) : π.H →L[ℂ] π.H :=
  if h : ∃ S, HasWeakOpChi m π f S then h.choose else 0

/-- `π(∑ f_i) = ∑ π(f_i)`. -/
theorem HasWeakOpChi.sum {m : Measure d.GmodAG} {π : UnitaryRep ↥d.G} {ι : Type*} (s : Finset ι)
    {f : ι → ↥d.G → ℂ} {S : ι → π.H →L[ℂ] π.H} (h : ∀ i ∈ s, HasWeakOpChi m π (f i) (S i)) :
    HasWeakOpChi m π (fun g => ∑ i ∈ s, f i g) (∑ i ∈ s, S i) := by
  intro v hv w hw
  simp only [Finset.sum_mul, sum_apply, inner_sum]
  rw [integral_finsetSum s fun i hi => (h i hi v hv w hw).1]
  exact ⟨integrable_finsetSum s fun i hi => (h i hi v hv w hw).1,
    Finset.sum_congr rfl fun i hi => (h i hi v hv w hw).2⟩

/-- **The operator `π(f)` is determined by its coefficients**, as the smooth vectors are dense. -/
theorem HasWeakOpChi.unique {m : Measure d.GmodAG} {π : UnitaryRep ↥d.G} {f : ↥d.G → ℂ}
    {S S' : π.H →L[ℂ] π.H} (h : HasWeakOpChi m π f S) (h' : HasWeakOpChi m π f S') : S = S' := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have hd : Dense (localSmoothVectors F π : Set π.H) := by
    rw [localSmoothVectors_of_isUltrametricDist]
    exact dense_smoothVectors_of_compactOpen
      (fun _ hU => exists_compactOpenSubgroup_subset (G₀ := ↥d.G) _ hU) π
  exact hd.clm_ext_of_inner hd fun v hv w hw => (h v hv w hw).2.symm.trans (h' v hv w hw).2

theorem HasWeakOpChi.opOfChi_eq {m : Measure d.GmodAG} {π : UnitaryRep ↥d.G} {f : ↥d.G → ℂ}
    {S : π.H →L[ℂ] π.H} (h : HasWeakOpChi m π f S) : opOfChi m π f = S := by
  have h1 : ∃ S, HasWeakOpChi m π f S := ⟨S, h⟩
  rw [opOfChi, dite_eq_left_of_eq_true (eq_true h1)]
  exact h1.choose_spec.unique h

/-- **The operator of a translate**: if `f(a g) = χ(a)⁻¹ f(g)` for `a ∈ A_G(F)`, `π` has central
character `χ` and `π(f) = S`, the function `g ↦ f(x⁻¹ g y)` has the operator `π(x) S π(y)⁻¹`. -/
theorem HasWeakOpChi.translate {χ : CentralCharOn d} {m : Measure d.GmodAG} [m.IsMulLeftInvariant]
    [m.IsMulRightInvariant] {π : UnitaryRep ↥d.G}
    (hπ : HasCentralChar π d.AG fun a => ((χ.toHom a : Circle) : ℂ)) {f : ↥d.G → ℂ}
    (hf : IsChiEquivariant d χ f) {S : π.H →L[ℂ] π.H} (h : HasWeakOpChi m π f S) (x y : ↥d.G) :
    HasWeakOpChi m π (fun g => f (x⁻¹ * g * y)) (π.ρ x ∘L S ∘L π.ρ y⁻¹) := by
  intro v hv w hw
  have hinner (u : π.H) : ⟪π.ρ x⁻¹ w, u⟫_ℂ = ⟪w, π.ρ x u⟫_ℂ :=
    (π.isUnitary.inner_map_right x w u).symm
  -- the coefficient of `f` at `π(y⁻¹) v`, `π(x⁻¹) w`, as a function on `A_G(F)\G(F)`
  let φ (g : ↥d.G) : ℂ := f g * ⟪π.ρ x⁻¹ w, π.ρ g (π.ρ y⁻¹ v)⟫_ℂ
  have hφa (a : ↥d.AG) (g : ↥d.G) : φ (a * g) = φ g := by
    have h1 : π.ρ (a * g) (π.ρ y⁻¹ v) = ((χ.toHom a : Circle) : ℂ) • π.ρ g (π.ρ y⁻¹ v) := by
      rw [map_mul]
      exact DFunLike.congr_fun (hπ a) _
    simp only [φ]
    rw [hf a g, h1, inner_smul_right, Circle.coe_inv]
    field_simp [Circle.coe_ne_zero]
  have hφ (g : ↥d.G) : φ (Quotient.out (QuotientGroup.mk g : d.GmodAG)) = φ g := by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul d.AG g
    rw [ha, Subgroup.mem_center_iff.1 (d.AG_le_center a.property) g, hφa]
  have hq (q : d.GmodAG) : f (x⁻¹ * Quotient.out q * y) * ⟪w, π.ρ (Quotient.out q) v⟫_ℂ =
      φ (Quotient.out
        ((QuotientGroup.mk x⁻¹ : d.GmodAG) * q * (QuotientGroup.mk y : d.GmodAG))) := by
    have h1 : (QuotientGroup.mk x⁻¹ : d.GmodAG) * q * (QuotientGroup.mk y : d.GmodAG) =
        QuotientGroup.mk (x⁻¹ * Quotient.out q * y) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.out_eq']
    rw [h1, hφ]
    simp only [φ]
    have h2 : π.ρ x (π.ρ (x⁻¹ * Quotient.out q * y) (π.ρ y⁻¹ v)) = π.ρ (Quotient.out q) v := by
      change (π.ρ x * (π.ρ (x⁻¹ * Quotient.out q * y) * π.ρ y⁻¹)) v = _
      rw [← map_mul, ← map_mul]
      simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
    rw [hinner, h2]
  obtain ⟨h1, h2⟩ := h _ (rho_mem_localSmoothVectors π hv y⁻¹) _
    (rho_mem_localSmoothVectors π hw x⁻¹)
  simp only [hq]
  refine ⟨(h1.comp_mul_right _).comp_mul_left _, ?_⟩
  rw [integral_mul_left_eq_self (fun q => φ (Quotient.out (q * (QuotientGroup.mk y : d.GmodAG)))),
    integral_mul_right_eq_self fun q : d.GmodAG => φ (Quotient.out q)]
  exact h2.trans (hinner _)

/-- **The operator of a translate**: `π(f^{x,y}) = π(x) π(f) π(y)⁻¹` for `f^{x,y}(g) = f(x⁻¹ g y)`,
if `f(a g) = χ(a)⁻¹ f(g)` for `a ∈ A_G(F)` and `π` has central character `χ`.  If `π(f)` is not
defined, neither is `π(f^{x,y})`, and both sides are `0`. -/
theorem opOfChi_translate {χ : CentralCharOn d} {m : Measure d.GmodAG} [m.IsMulLeftInvariant]
    [m.IsMulRightInvariant] {π : UnitaryRep ↥d.G}
    (hπ : HasCentralChar π d.AG fun a => ((χ.toHom a : Circle) : ℂ)) {f : ↥d.G → ℂ}
    (hf : IsChiEquivariant d χ f) (x y : ↥d.G) :
    opOfChi m π (fun g => f (x⁻¹ * g * y)) = π.ρ x ∘L opOfChi m π f ∘L π.ρ y⁻¹ := by
  by_cases h : ∃ S, HasWeakOpChi m π f S
  · obtain ⟨S, hS⟩ := h
    rw [hS.opOfChi_eq, (hS.translate hπ hf x y).opOfChi_eq]
  · have hf' : IsChiEquivariant d χ (fun g => f (x⁻¹ * g * y)) := fun a g => by
      dsimp only
      have hc := Subgroup.mem_center_iff.1 (d.AG_le_center a.property) x⁻¹
      rw [← mul_assoc x⁻¹, hc, mul_assoc, mul_assoc, hf a, ← mul_assoc]
    have h' : ¬ ∃ S, HasWeakOpChi m π (fun g => f (x⁻¹ * g * y)) S := by
      rintro ⟨S', hS'⟩
      have hback := hS'.translate hπ hf' x⁻¹ y⁻¹
      have hfun : (fun g => f (x⁻¹ * ((x⁻¹)⁻¹ * g * y⁻¹) * y)) = f := funext fun g => by
        simp only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      rw [hfun] at hback
      exact h ⟨_, hback⟩
    simp [opOfChi, h, h']

/-- `π(f) = S` is carried to `π'(f) = U S U⁻¹` by a unitary equivalence `U : π ≃ π'`; the analogue
on `G(F)` is `HasWeakOp.of_equiv`. -/
theorem HasWeakOpChi.of_equiv {m : Measure d.GmodAG} {π π' : UnitaryRep ↥d.G}
    (U : π.H ≃ₗᵢ[ℂ] π'.H) (hU : ∀ g v, U (π.ρ g v) = π'.ρ g (U v)) {f : ↥d.G → ℂ}
    {S : π.H →L[ℂ] π.H} {S' : π'.H →L[ℂ] π'.H} (hS : ∀ v, S' (U v) = U (S v))
    (h : HasWeakOpChi m π f S) : HasWeakOpChi m π' f S' := by
  have hU' (g) (v) : U.symm (π'.ρ g v) = π.ρ g (U.symm v) :=
    U.symm_apply_eq.2 (by rw [hU, U.apply_symm_apply])
  have hs {v} (hv : v ∈ localSmoothVectors F π') : U.symm v ∈ localSmoothVectors F π := by
    rw [localSmoothVectors_of_isUltrametricDist] at hv ⊢
    exact map_mem_smoothVectors (A := U.symm.toContinuousLinearEquiv.toContinuousLinearMap) hU' hv
  intro v hv w hw
  have h1 := h _ (hs hv) _ (hs hw)
  have h2 (x y) : ⟪U.symm x, y⟫_ℂ = ⟪x, U y⟫_ℂ := by
    rw [← U.inner_map_map, U.apply_symm_apply]
  simp only [h2, hU, ← hS, U.apply_symm_apply] at h1
  exact h1

namespace GGPData

/-! ## 2. Which orbits contain representations with central character `χ` -/

namespace ParIndData

variable {D : d.ParIndData} {L : d.ReducedLeviDatum} {hL : d.IsLevi D.FW D.FV L.M}

/-- **The dichotomy**: either some `π_{ν₀}` has central character `χ`, or `χ` differs from the
central character `η` of `π_0` at some `a ∈ A_G(F)` with `H_M(a) = 0`. -/
theorem exists_hasCentralChar_or {η : ↥d.AG →* Circle}
    (hη : HasCentralChar (d.parInd D) d.AG fun a => (η a : ℂ)) (χ : ↥d.AG →* Circle) :
    (∃ ν₀, HasCentralChar (d.parInd (D.unramTwist L hL ν₀)) d.AG fun a => (χ a : ℂ)) ∨
      ∃ a : ↥d.AG, L.HM (L.ofAG a) = 0 ∧ η a ≠ χ a := by
  refine or_iff_not_imp_right.2 fun h => ?_
  push Not at h
  -- `χ η⁻¹` is trivial on the kernel of `a ↦ H_M(a)`, whose image is a lattice
  let H : Additive ↥d.AG →+ L.aM := AddMonoidHom.mk' (fun a => L.HM (L.ofAG a.toMul))
    fun a b => L.HM_mul (L.ofAG a.toMul) (L.ofAG b.toMul)
  have hle : H.range ≤ L.rangeHM := by rintro _ ⟨a, rfl⟩; exact ⟨_, rfl⟩
  have hd : DiscreteTopology L.rangeHM := L.rangeHM_isLattice.1
  have : DiscreteTopology H.range := DiscreteTopology.of_continuous_injective
    (continuous_inclusion hle) (Set.inclusion_injective hle)
  let θ : AddChar (Additive ↥d.AG) Circle :=
    { toFun := fun a => χ a.toMul * (η a.toMul)⁻¹
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b => by
        rw [toMul_add, map_mul, map_mul, mul_inv, mul_mul_mul_comm] }
  obtain ⟨ℓ, hℓ⟩ := H.exists_circleExp_eq θ fun a ha => by
    change χ a.toMul * (η a.toMul)⁻¹ = 1
    rw [h a.toMul ha, mul_inv_cancel]
  classical
  have h3 : L.dualPairₗ (fun c => ℓ (Pi.single c 1)) = ℓ :=
    LinearMap.pi_ext' fun c => LinearMap.ext_ring (L.dualPair_single _ c)
  refine ⟨fun c => ℓ (Pi.single c 1), fun a => ?_⟩
  have h1 : L.unitaryUnramChar (fun c => ℓ (Pi.single c 1)) (L.ofAG a) = χ a * (η a)⁻¹ :=
    (congrArg Circle.exp (DFunLike.congr_fun h3 (L.HM (L.ofAG a)))).trans (hℓ (.ofMul a))
  refine (hasCentralChar_unramTwist hη _ a).trans (congrArg (· • _) ?_)
  refine (congrArg (fun z : Circle => (z : ℂ) * (η a : ℂ)) h1).trans ?_
  rw [← Circle.coe_mul, inv_mul_cancel_right]

/-- **`P_χ` of a wave packet is `0`** if the central character of the `π_ν` differs from `χ` at
some `a ∈ A_G(F)` with `H_M(a) = 0`. -/
theorem chiProj_wavePacket_eq_zero {η : ↥d.AG → ℂ} (hη : HasCentralChar (d.parInd D) d.AG η)
    (χ : CentralCharOn d) {a : ↥d.AG} (ha : L.HM (L.ofAG a) = 0)
    (hne : η a ≠ ((χ.toHom a : Circle) : ℂ)) (μ : L.aMDual → ℝ)
    (T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H) :
    chiProj d χ (D.wavePacket L hL μ T) = 0 := by
  funext g
  have hη' (ν : L.aMDual) : (d.parInd (D.unramTwist L hL ν)).ρ a = η a • 1 := by
    refine (hasCentralChar_unramTwist (L := L) (hL := hL) hη ν a).trans (congrArg (· • _) ?_)
    have h : L.unitaryUnramChar ν (L.ofAG a) = 1 := by
      rw [L.unitaryUnramChar_apply, ha, L.dualPair_zero_right, Circle.exp_zero]
    exact (congrArg (fun z : Circle => (z : ℂ) * η a) h).trans (one_mul _)
  -- `η(a) f(a g) = f(g)`
  have h1 (g : ↥d.G) : η a * D.wavePacket L hL μ T (a * g) = D.wavePacket L hL μ T g := by
    refine (integral_const_mul _ _).symm.trans (integral_congr_ae (.of_forall fun q => ?_))
    have h2 : (d.parInd (D.unramTwist L hL q.out)).ρ g⁻¹ =
        η a • (d.parInd (D.unramTwist L hL q.out)).ρ ((a : ↥d.G) * g)⁻¹ := by
      have h3 : g⁻¹ = ((a : ↥d.G) * g)⁻¹ * a := by group
      conv_lhs => rw [h3, map_mul, hη']
      exact (mul_smul_comm _ _ _).trans (congrArg _ (mul_one _))
    beta_reduce
    rw [h2, ContinuousLinearMap.smul_comp, hilbertTrace_smul]
    exact mul_left_comm _ _ _
  have h2 : η a * chiProj d χ (D.wavePacket L hL μ T) g =
      ((χ.toHom a : Circle) : ℂ) * chiProj d χ (D.wavePacket L hL μ T) g := by
    conv_lhs => rw [chiProj, ← integral_mul_left_eq_self _ a]
    rw [chiProj, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun b => ?_)
    beta_reduce
    rw [map_mul, Circle.coe_mul, Subgroup.coe_mul, mul_assoc (a : ↥d.G), ← h1 (b * g)]
    ring
  exact (mul_eq_mul_right_iff.1 h2).resolve_left hne

end ParIndData

/-! ## 3. Sections over the slice -/

namespace OrbitDatum

variable (X : d.OrbitDatum)

/-- **The smooth sections over the slice of an orbit**: `T_ν`, for `ν ∈ L.chiSlice`, is smooth along
`(a_M^G)^*`, bi-invariant under an open subgroup, and invariant under the intertwining operators
between the `π_ν`, `ν` in the slice. -/
structure IsSmoothSectionChi (T : X.Section) : Prop where
  contDiff : ∀ ν ∈ X.L.chiSlice, ContDiff ℝ ∞ fun x : ↥X.L.aMGDual => T (ν + x)
  isBiInvariant : ∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧
    X.D.IsBiInvariantSectionOn X.L X.hL X.L.chiSlice K' T
  isIntertwiningInvariant : X.D.IsIntertwiningInvariantOn X.L X.hL X.L.chiSlice T

/-- The wave packet `f_T(g) = ∫_{chiTorus} μ(ν) Trace(π_ν(g⁻¹) T_ν) dν` over the slice. -/
abbrev wavePacketChi (μ : X.L.aMDual → ℝ) (T : X.Section) : ↥d.G → ℂ :=
  X.D.wavePacketChi X.L X.hL μ T

variable {X}

/-- The restriction of a smooth section to the slice. -/
theorem IsSmoothSection.chi {T : X.Section} (hT : X.IsSmoothSection T) :
    X.IsSmoothSectionChi T where
  contDiff _ _ := hT.contDiff.comp (contDiff_const.add X.L.aMGDual.subtypeL.contDiff)
  isBiInvariant := hT.isBiInvariant.imp fun _ h =>
    ⟨h.1, (ParIndData.isBiInvariantSectionOn_univ.2 h.2).mono (Set.subset_univ _)⟩
  isIntertwiningInvariant :=
    (ParIndData.isIntertwiningInvariantOn_univ.2 hT.isIntertwiningInvariant).mono
      (Set.subset_univ _)

end OrbitDatum

/-! ## 4. The decomposition -/

/-- **The Plancherel decomposition of `𝒞(A_G(F)\G(F), χ⁻¹)`**: orbits `𝒪_i` of square-integrable
representations, each with a base point `σ_i` such that `i_P^G(σ_i)` has central character `χ`, and
smooth functions `μ_i ≥ 0`, such that every representation with central character `χ` induced from a
square-integrable one occurs in the slice of some `𝒪_i`, the wave packets over the slices are in
`𝒞(A_G(F)\G(F), χ⁻¹)` with known operators, and every function in this space is a finite sum of
them.  `m` is the measure on `A_G(F)\G(F)` in `π(f) = ∫ f(g) π(g) dm(g)`; the `μ_i` depend on it. -/
structure ChiPlancherel (χ : CentralCharOn d) (m : Measure d.GmodAG) where
  /-- the set of orbits -/
  ι : Type 1
  /-- the orbit `𝒪_i`, with its base point -/
  orbit : ι → d.OrbitDatum
  /-- the density `μ_i` of the Plancherel measure on `𝒪_i` -/
  μ : ∀ i, (orbit i).L.aMDual → ℝ
  hasCentralChar : ∀ i, HasCentralChar (d.parInd (orbit i).D) d.AG fun a =>
    ((χ.toHom a : Circle) : ℂ)
  contDiff_μ : ∀ i, ContDiff ℝ ∞ (μ i)
  μ_nonneg : ∀ i ν, 0 ≤ μ i ν
  μ_add : ∀ i ν, ∀ γ ∈ (orbit i).L.dualLattice, μ i (ν + γ) = μ i ν
  wavePacketChi_mem : ∀ i T, (orbit i).IsSmoothSectionChi T → ∀ IW : d.IwasawaDatum,
    (orbit i).wavePacketChi (μ i) T ∈ d.HCSchwartzChi χ IW
  /-- `π_ν(f_T) = T_ν` on the slice of `𝒪_i` -/
  hasWeakOpChi : ∀ i T, (orbit i).IsSmoothSectionChi T → ∀ ν ∈ (orbit i).L.chiSlice,
    HasWeakOpChi m ((orbit i).rep ν) ((orbit i).wavePacketChi (μ i) T) ((orbit i).op T ν)
  /-- `π(f_T) = 0` on the slices of the other orbits -/
  hasWeakOpChi_of_ne : ∀ i j, i ≠ j → ∀ T, (orbit i).IsSmoothSectionChi T →
    ∀ ν ∈ (orbit j).L.chiSlice,
      HasWeakOpChi m ((orbit j).rep ν) ((orbit i).wavePacketChi (μ i) T) 0
  exists_isEquivalent : ∀ X : d.OrbitDatum,
    (HasCentralChar (d.parInd X.D) d.AG fun a => ((χ.toHom a : Circle) : ℂ)) →
      ∃ i, ∃ ν ∈ (orbit i).L.chiSlice, (d.parInd X.D).IsEquivalent ((orbit i).rep ν)
  exists_eq_sum : ∀ (IW : d.IwasawaDatum), ∀ f ∈ d.HCSchwartzChi χ IW,
    ∃ (S : Finset ι) (T : ∀ i, (orbit i).Section), (∀ i ∈ S, (orbit i).IsSmoothSectionChi (T i)) ∧
      ∀ g, f g = ∑ i ∈ S, (orbit i).wavePacketChi (μ i) (T i) g

/-- `π(P_χ f)`, up to the constant that compares the measures of `G(F)` and `A_G(F)\G(F)`. -/
private theorem exists_hasWeakOpChi_chiProj (χ : CentralCharOn d) (m : Measure d.GmodAG)
    [m.IsHaarMeasure] : ∃ c : ℝ, 0 < c ∧ ∀ (π : UnitaryRep ↥d.G),
      (HasCentralChar π d.AG fun a => ((χ.toHom a : Circle) : ℂ)) → ∀ f S, HasWeakOp π f S →
        HasWeakOpChi m π (fun g => c * chiProj d χ f g) S := by
  obtain ⟨c, hc, h⟩ := exists_integral_chiProj_mul_eq d χ m
  refine ⟨c, hc, fun π hπ f S hS v hv w hw => ?_⟩
  rw [localSmoothVectors_of_isUltrametricDist] at hv hw
  obtain ⟨h1, h2⟩ := hS v hv w hw
  obtain ⟨h3, h4⟩ := h π hπ f v w h1
  simp only [mul_assoc]
  exact ⟨h3.const_mul _, by rw [integral_const_mul, ← h4, h2]⟩

namespace OrbitDatum

variable {X : d.OrbitDatum} {ν₀ : X.L.aMDual} {χ : CentralCharOn d}

/-- **`P_χ` of a wave packet on an orbit** is a wave packet over the slice, for a base point
`σ_{iν₀}` for which `i_P^G(σ_{iν₀})` has central character `χ`. -/
private theorem exists_wavePacketChi_eq
    (hν₀ : HasCentralChar (X.rep ν₀) d.AG fun a => ((χ.toHom a : Circle) : ℂ))
    {μ : X.L.aMDual → ℝ} (hμ : Continuous μ)
    (hμL : ∀ ν, ∀ γ ∈ X.L.dualLattice, μ (ν + γ) = μ ν)
    (hX : ∀ T, X.IsSmoothSection T →
      ∀ IW : d.IwasawaDatum, LocalIsSchwartz F IW.xiHC d.logNormG (X.wavePacket μ T)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T₀ : X.Section) (T : (X.shift ν₀).Section), X.IsSmoothSection T₀ →
      (∀ ν ∈ X.L.chiSlice, X.shiftSection ν₀ T₀ ν = T ν) →
        ∀ g, chiProj d χ (X.wavePacket μ T₀) g =
          C * (X.shift ν₀).wavePacketChi (fun ν : X.L.aMDual => μ (ν₀ + ν)) T g := by
  obtain ⟨C, hC, h⟩ := ParIndData.exists_chiProj_wavePacket_eq (L := (X.shift ν₀).L)
    (hL := (X.shift ν₀).hL) (ParIndData.isAdmissible_parInd_of_isSquareIntegrable
      (X.shift ν₀).isSquareIntegrable) χ hν₀
  refine ⟨C, hC, fun T₀ T hT₀ hT => ?_⟩
  obtain ⟨IW⟩ := d.exists_iwasawaDatum
  have hs := (X.isSmoothSection_shiftSection_iff ν₀).2 hT₀
  have hw := X.wavePacket_shiftSection ν₀ hμL
    fun ν _ hγ => hT₀.isIntertwiningInvariant.map_add hγ ν
  rw [← hw]
  have hf := hX T₀ hT₀ IW
  rw [← hw] at hf
  refine h (fun ν : X.L.aMDual => μ (ν₀ + ν)) (hμ.comp (continuous_const.add continuous_id))
    (fun ν γ hγ => (congrArg μ (add_assoc ν₀ ν γ).symm).trans (hμL _ γ hγ)) T _
    hs.contDiff.continuous hs.isBiInvariant hs.isIntertwiningInvariant hT ?_
  exact integrable_chiProj d χ IW hf

/-- Every smooth section over the slice comes from a smooth section over the whole orbit. -/
private theorem exists_isSmoothSection_of_chi
    (hν₀ : HasCentralChar (X.rep ν₀) d.AG fun a => ((χ.toHom a : Circle) : ℂ))
    {T : (X.shift ν₀).Section} (hT : (X.shift ν₀).IsSmoothSectionChi T) :
    ∃ T₀, X.IsSmoothSection T₀ ∧ ∀ ν ∈ X.L.chiSlice, X.shiftSection ν₀ T₀ ν = T ν := by
  obtain ⟨T', h1, h2, h3, h4⟩ := ParIndData.exists_extendSection (hL := (X.shift ν₀).hL) hν₀
    hT.contDiff hT.isBiInvariant hT.isIntertwiningInvariant
  obtain ⟨T₀, rfl⟩ := X.exists_shiftSection_eq ν₀ T'
  exact ⟨T₀, (X.isSmoothSection_shiftSection_iff ν₀).1 ⟨h1, h2, h3⟩, h4⟩

/-- A representation with central character `χ` attached to the orbit occurs in the slice. -/
private theorem exists_mem_chiSlice_isEquivalent
    (hν₀ : HasCentralChar (X.rep ν₀) d.AG fun a => ((χ.toHom a : Circle) : ℂ)) {ν₁ : X.L.aMDual}
    (hν₁ : HasCentralChar (X.rep ν₁) d.AG fun a => ((χ.toHom a : Circle) : ℂ)) :
    ∃ ν ∈ X.L.chiSlice, (X.rep ν₁).IsEquivalent ((X.shift ν₀).rep ν) := by
  have h1 : (X.rep ν₁).IsEquivalent ((X.shift ν₀).rep (ν₁ - ν₀)) := by
    obtain ⟨U, hU, -⟩ := X.exists_shiftEquiv ν₀ (ν₁ - ν₀)
    have h : (X.rep (ν₀ + (ν₁ - ν₀))).IsEquivalent ((X.shift ν₀).rep (ν₁ - ν₀)) := ⟨U, hU⟩
    rwa [add_sub_cancel] at h
  rcases subsingleton_or_nontrivial (X.rep ν₁).H with h2 | h2
  · -- (the space of `π_ν` is not `0`, but this is not needed)
    have U := ((X.D.twistEquiv X.L X.hL ν₁).symm.trans (X.D.twistEquiv X.L X.hL ν₀)).trans
      ((X.shift ν₀).D.twistEquiv (X.shift ν₀).L (X.shift ν₀).hL 0)
    have := U.symm.toEquiv.subsingleton
    exact ⟨0, zero_mem _, U, fun _ _ => Subsingleton.elim _ _⟩
  · refine ⟨ν₁ - ν₀, fun a => ?_, h1⟩
    have h5 := hν₁.of_equiv h1 a
    have h6 := ParIndData.hasCentralChar_unramTwist (hL := (X.shift ν₀).hL) hν₀ (ν₁ - ν₀) a
    have : Nontrivial ((X.shift ν₀).rep (ν₁ - ν₀)).H := h1.choose.symm.toEquiv.nontrivial
    have h7 := smul_left_injective ℂ one_ne_zero (h6.symm.trans h5)
    exact Circle.coe_injective (mul_right_cancel₀ (Circle.coe_ne_zero (χ.toHom a))
      (h7.trans (one_mul _).symm))

/-- The operators of a function on an orbit, after the change of base point. -/
private theorem hasWeakOp_shift {T₀ : X.Section} {T : (X.shift ν₀).Section} {ν : X.L.aMDual}
    (hT : X.shiftSection ν₀ T₀ ν = T ν) {f : ↥d.G → ℂ}
    (hf : HasWeakOp (X.rep (ν₀ + ν)) f (X.op T₀ (ν₀ + ν))) :
    HasWeakOp ((X.shift ν₀).rep ν) f ((X.shift ν₀).op T ν) := by
  obtain ⟨U, hU, hUop⟩ := X.exists_shiftEquiv ν₀ ν
  have h : (X.shift ν₀).op (X.shiftSection ν₀ T₀) ν = (X.shift ν₀).op T ν :=
    congrArg ((X.shift ν₀).D.twistConj (X.shift ν₀).L (X.shift ν₀).hL ν) hT
  rw [← h]
  have h1 := @HasWeakOp.of_equiv F _ _ d (X.rep (ν₀ + ν)) ((X.shift ν₀).rep ν)
  have h2 := h1 U hU (f := f) (S := X.op T₀ (ν₀ + ν))
    (S' := (X.shift ν₀).op (X.shiftSection ν₀ T₀) ν)
  exact h2 (hUop T₀) hf

private theorem hasWeakOp_shift_zero {ν : X.L.aMDual} {f : ↥d.G → ℂ}
    (hf : HasWeakOp (X.rep (ν₀ + ν)) f 0) : HasWeakOp ((X.shift ν₀).rep ν) f 0 := by
  have h (Y : d.OrbitDatum) (ν) : Y.op 0 ν = 0 := Y.D.twistConj_zero Y.L Y.hL ν
  rw [← h] at hf ⊢
  exact hasWeakOp_shift (X := X) (ν₀ := ν₀) (ν := ν) (T₀ := 0) (T := 0)
    (X.D.twistConj_zero X.L X.hL ν₀) hf

/-- `P_χ` of a wave packet on an orbit without representations of central character `χ` is `0`. -/
private theorem chiProj_wavePacket_eq_zero
    (h : ¬ ∃ ν₀, HasCentralChar (X.rep ν₀) d.AG fun a => ((χ.toHom a : Circle) : ℂ))
    (μ : X.L.aMDual → ℝ) (T : X.Section) : chiProj d χ (X.wavePacket μ T) = 0 := by
  obtain ⟨η, hη⟩ := ParIndData.exists_hasCentralChar
    ((UnitaryRep.isIrreducible_comapCME _ X.D.σ).1 X.isSquareIntegrable.1)
  obtain ⟨a, ha, hne⟩ := (ParIndData.exists_hasCentralChar_or (L := X.L) (hL := X.hL) hη
    χ.toHom).resolve_left h
  exact ParIndData.chiProj_wavePacket_eq_zero hη χ ha (fun h => hne (Circle.coe_injective h)) μ T

end OrbitDatum

/-- The orbits in `Θ` that contain a representation with central character `χ`. -/
private def IsGoodOrbit (Θ : Set d.OrbitDatum) (χ : CentralCharOn d) (X : d.OrbitDatum) : Prop :=
  X ∈ Θ ∧ ∃ ν₀, HasCentralChar (X.rep ν₀) d.AG fun a => ((χ.toHom a : Circle) : ℂ)

/-- The finite sum: `f = c P_χ f₀` with `f₀ ∈ 𝒞(G(F))`, a finite sum of wave packets, and `c P_χ` of
the wave packet on an orbit `X` is a wave packet on the slice of `X.shift (ν₀ X)`, or `0`. -/
private theorem exists_eq_sum_of_key {χ : CentralCharOn d} {μ : ∀ X : d.OrbitDatum, X.L.aMDual → ℝ}
    {Θ : Set d.OrbitDatum} {IW : d.IwasawaDatum}
    (hX : ∀ (X : d.OrbitDatum) (T : X.Section), X.IsSmoothSection T →
      LocalIsSchwartz F IW.xiHC d.logNormG (X.wavePacket (μ X) T))
    (hsum : ∀ f : ↥d.G → ℂ, LocalIsSchwartz F IW.xiHC d.logNormG f →
      ∃ (S : Finset d.OrbitDatum) (T : ∀ X : d.OrbitDatum, X.Section), ↑S ⊆ Θ ∧
        (∀ X ∈ S, X.IsSmoothSection (T X)) ∧ ∀ g, f g = ∑ X ∈ S, X.wavePacket (μ X) (T X) g)
    {c : ℝ} (hc : 0 < c) {ν₀ : ∀ i : {X // IsGoodOrbit Θ χ X}, i.val.L.aMDual}
    {μ' : ∀ i : {X // IsGoodOrbit Θ χ X}, i.val.L.aMDual → ℝ}
    (key : ∀ (i : {X // IsGoodOrbit Θ χ X}) (T₀ : i.val.Section), i.val.IsSmoothSection T₀ →
      ∀ T : (i.val.shift (ν₀ i)).Section,
        (∀ ν ∈ i.val.L.chiSlice, i.val.shiftSection (ν₀ i) T₀ ν = T ν) →
          (i.val.shift (ν₀ i)).wavePacketChi (μ' i) T =
            fun g => (c : ℂ) * chiProj d χ (i.val.wavePacket (μ i.val) T₀) g)
    {f : ↥d.G → ℂ} (hf : f ∈ d.HCSchwartzChi χ IW) :
    ∃ (S : Finset {X // IsGoodOrbit Θ χ X}) (T : ∀ i, (i.val.shift (ν₀ i)).Section),
      (∀ i ∈ S, (i.val.shift (ν₀ i)).IsSmoothSectionChi (T i)) ∧
        ∀ g, f g = ∑ i ∈ S, (i.val.shift (ν₀ i)).wavePacketChi (μ' i) (T i) g := by
  obtain ⟨f₀, hf₀, hf₀'⟩ := exists_chiProj_eq d χ
    (const_mul_mem_HCSchwartzChi d χ hf ((c : ℂ)⁻¹))
  obtain ⟨S, T, hS, hT, hfS⟩ := hsum f₀ hf₀
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have h1 (g) : f g = ∑ X ∈ S, (c : ℂ) * chiProj d χ (X.wavePacket (μ X) (T X)) g := by
    have h2 : f g = c * chiProj d χ f₀ g := by rw [hf₀', mul_inv_cancel_left₀ hc0]
    rw [h2, ← Finset.mul_sum]
    refine congrArg _ ?_
    simp only [chiProj, hfS, Finset.mul_sum]
    exact integral_finsetSum S fun X hX' => integrable_chiProj d χ IW (hX X _ (hT X hX')) g
  classical
  refine ⟨S.subtype (IsGoodOrbit Θ χ), fun i => i.val.shiftSection (ν₀ i) (T i.val), fun i hi =>
    ((i.val.isSmoothSection_shiftSection_iff (ν₀ i)).2 (hT _ (Finset.mem_subtype.1 hi))).chi,
    fun g => ?_⟩
  rw [h1, Finset.sum_congr rfl fun i hi => congrFun
    (key i _ (hT _ (Finset.mem_subtype.1 hi)) _ fun _ _ => rfl) g]
  refine Eq.trans (Finset.sum_filter_of_ne fun X hX' h3 => ⟨hS hX', ?_⟩).symm
    (Finset.sum_subtype_eq_sum_filter (s := S) (p := IsGoodOrbit Θ χ)
      (fun X => (c : ℂ) * chiProj d χ (X.wavePacket (μ X) (T X)) g)).symm
  -- `P_χ` is `0` on the other orbits
  by_contra h4
  refine h3 ?_
  rw [OrbitDatum.chiProj_wavePacket_eq_zero h4, Pi.zero_apply, mul_zero]

/-- **The Plancherel decomposition of `𝒞(A_G(F)\G(F), χ⁻¹)` exists** (Beuzart-Plessis, Theorem
2.6.1, p. 53, for functions with a central character; Thesis §2.6), by `waldspurger2003_plancherel`
and `P_χ`. -/
theorem nonempty_chiPlancherel (χ : CentralCharOn d) (m : Measure d.GmodAG) [m.IsHaarMeasure] :
    Nonempty (ChiPlancherel χ m) := by
  obtain ⟨μ, Θ, hμ, hX, hΘ, hne, hsum⟩ := waldspurger2003_plancherel d
  obtain ⟨c, hc, hP⟩ := exists_hasWeakOpChi_chiProj χ m
  -- for the orbits that contain a representation with central character `χ`, move the base point
  choose ν₀ hν₀ using fun i : {X // IsGoodOrbit Θ χ X} => i.property.2
  choose C hC hCP using fun i : {X // IsGoodOrbit Θ χ X} =>
    OrbitDatum.exists_wavePacketChi_eq (hν₀ i) (hμ i.val).1.continuous (hμ i.val).2.2
      fun T hT => (hX i.val T hT).1
  let μ' (i : {X // IsGoodOrbit Θ χ X}) (ν : i.val.L.aMDual) : ℝ := c * C i * μ i.val (ν₀ i + ν)
  -- `c P_χ` of the wave packet of `T₀` is the wave packet of `T` over the slice
  have key (i : {X // IsGoodOrbit Θ χ X}) (T₀ : i.val.Section) (hT₀ : i.val.IsSmoothSection T₀)
      (T : (i.val.shift (ν₀ i)).Section)
      (hT : ∀ ν ∈ i.val.L.chiSlice, i.val.shiftSection (ν₀ i) T₀ ν = T ν) :
      (i.val.shift (ν₀ i)).wavePacketChi (μ' i) T =
        fun g => (c : ℂ) * chiProj d χ (i.val.wavePacket (μ i.val) T₀) g := funext fun g => by
    rw [hCP i T₀ T hT₀ hT, ← mul_assoc, ← Complex.ofReal_mul]
    exact ParIndData.wavePacketChi_const_mul _ _
  refine ⟨{
    ι := {X // IsGoodOrbit Θ χ X}
    orbit := fun i => i.val.shift (ν₀ i)
    μ := μ'
    hasCentralChar := hν₀
    contDiff_μ := fun i =>
      contDiff_const.mul ((hμ i.val).1.comp (contDiff_const.add contDiff_id))
    μ_nonneg := fun i ν => mul_nonneg (mul_nonneg hc.le (hC i).le) ((hμ i.val).2.1 _)
    μ_add := fun i ν γ hγ => congrArg (c * C i * ·)
      ((congrArg (μ i.val) (add_assoc _ ν γ).symm).trans ((hμ i.val).2.2 _ γ hγ))
    wavePacketChi_mem := fun i T hT IW => ?_
    hasWeakOpChi := fun i T hT ν hν => ?_
    hasWeakOpChi_of_ne := fun i j hij T hT ν hν => ?_
    exists_isEquivalent := fun X hXχ => ?_
    exists_eq_sum := fun IW f hf => ?_ }⟩
  · -- the wave packets are in `𝒞(A_G(F)\G(F), χ⁻¹)`
    obtain ⟨T₀, h1, h2⟩ := OrbitDatum.exists_isSmoothSection_of_chi (hν₀ i) hT
    rw [key i T₀ h1 T h2]
    exact const_mul_mem_HCSchwartzChi d χ
      (chiProj_mem_HCSchwartzChi d χ IW ((hX i.val T₀ h1).1 IW)) c
  · -- their operators on the same orbit
    obtain ⟨T₀, h1, h2⟩ := OrbitDatum.exists_isSmoothSection_of_chi (hν₀ i) hT
    rw [key i T₀ h1 T h2]
    exact hP _ (ParIndData.hasCentralChar_of_mem_chiSlice (hν₀ i) hν) _ _
      (OrbitDatum.hasWeakOp_shift (h2 ν hν) ((hX i.val T₀ h1).2 _))
  · -- their operators on the other orbits
    obtain ⟨T₀, h1, h2⟩ := OrbitDatum.exists_isSmoothSection_of_chi (hν₀ i) hT
    rw [key i T₀ h1 T h2]
    exact hP _ (ParIndData.hasCentralChar_of_mem_chiSlice (hν₀ j) hν) _ _
      (OrbitDatum.hasWeakOp_shift_zero (hne i.val i.property.1 j.val j.property.1
        (fun h => hij (Subtype.ext h)) T₀ h1 _))
  · -- every orbit with central character `χ` occurs
    obtain ⟨X₀, hX₀, ν₁, h1⟩ := hΘ X
    have h2 := hXχ.of_equiv h1
    obtain ⟨ν, hν, h3⟩ := OrbitDatum.exists_mem_chiSlice_isEquivalent
      (hν₀ ⟨X₀, hX₀, ν₁, h2⟩) h2
    exact ⟨⟨X₀, hX₀, ν₁, h2⟩, ν, hν, h1.trans h3⟩
  · -- the finite sums
    exact exists_eq_sum_of_key (fun X T hT => (hX X T hT).1 IW) (hsum IW) hc key hf

/-- **The operators of a finite sum of wave packets** `f = ∑_{i ∈ S} f_{T_i}`: `π_ν(f) = T_i(ν)` on
the slice of `𝒪_i`, `i ∈ S`, and `π_ν(f) = 0` on the other slices. -/
theorem ChiPlancherel.hasWeakOpChi_sum {χ : CentralCharOn d} {m : Measure d.GmodAG}
    (A : ChiPlancherel χ m) (S : Finset A.ι) {T : ∀ i, (A.orbit i).Section}
    (hT : ∀ i ∈ S, (A.orbit i).IsSmoothSectionChi (T i)) :
    (∀ i ∈ S, ∀ ν ∈ (A.orbit i).L.chiSlice, HasWeakOpChi m ((A.orbit i).rep ν)
      (fun g => ∑ j ∈ S, (A.orbit j).wavePacketChi (A.μ j) (T j) g) ((A.orbit i).op (T i) ν)) ∧
    ∀ i ∉ S, ∀ ν ∈ (A.orbit i).L.chiSlice, HasWeakOpChi m ((A.orbit i).rep ν)
      (fun g => ∑ j ∈ S, (A.orbit j).wavePacketChi (A.μ j) (T j) g) 0 := by
  classical
  have h (i ν) (hν : ν ∈ (A.orbit i).L.chiSlice) : HasWeakOpChi m ((A.orbit i).rep ν)
      (fun g => ∑ j ∈ S, (A.orbit j).wavePacketChi (A.μ j) (T j) g)
      (∑ j ∈ S, if j = i then (A.orbit i).op (T i) ν else 0) := by
    refine HasWeakOpChi.sum S fun j hj => ?_
    split_ifs with hji
    · subst hji
      exact A.hasWeakOpChi j _ (hT j hj) ν hν
    · exact A.hasWeakOpChi_of_ne j i hji _ (hT j hj) ν hν
  refine ⟨fun i hi ν hν => ?_, fun i hi ν hν => ?_⟩
  · simpa only [Finset.sum_ite_eq', hi, ite_true] using h i ν hν
  · simpa only [Finset.sum_ite_eq', hi, ite_false] using h i ν hν

/-- **The decomposition of `f ∈ 𝒞(A_G(F)\G(F), χ⁻¹)`, with its operators**: `f` is a finite sum of
wave packets over the slices of orbits `𝒪_i`, `i ∈ S`, of smooth sections `T_i`, the operator
`π_ν(f)` is `T_i(ν)` on the slice of `𝒪_i`, `i ∈ S`, and it is `0` on the other slices.
The operators are given by `HasWeakOpChi`, which includes the convergence of the integrals;
`HasWeakOpChi.opOfChi_eq` gives the values of `opOfChi`. -/
theorem ChiPlancherel.exists_eq_sum_opOfChi {χ : CentralCharOn d} {m : Measure d.GmodAG}
    (A : ChiPlancherel χ m) {IW : d.IwasawaDatum} {f : ↥d.G → ℂ} (hf : f ∈ d.HCSchwartzChi χ IW) :
    ∃ (S : Finset A.ι) (T : ∀ i, (A.orbit i).Section),
      (∀ i ∈ S, (A.orbit i).IsSmoothSectionChi (T i)) ∧
      (∀ g, f g = ∑ i ∈ S, (A.orbit i).wavePacketChi (A.μ i) (T i) g) ∧
      (∀ i ∈ S, ∀ ν ∈ (A.orbit i).L.chiSlice,
        HasWeakOpChi m ((A.orbit i).rep ν) f ((A.orbit i).op (T i) ν)) ∧
      ∀ i ∉ S, ∀ ν ∈ (A.orbit i).L.chiSlice, HasWeakOpChi m ((A.orbit i).rep ν) f 0 := by
  obtain ⟨S, T, hT, hfS⟩ := A.exists_eq_sum IW f hf
  obtain rfl := funext hfS
  exact ⟨S, T, hT, hfS, A.hasWeakOpChi_sum S hT⟩

end GGPData

end GSpinGGP
