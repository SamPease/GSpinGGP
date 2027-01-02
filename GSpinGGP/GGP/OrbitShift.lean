/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.InducedIntertwining
import GSpinGGP.GGP.WavePacketChi
import GSpinGGP.Literature.Plancherel

/-!
# Change of the base point of an orbit of square-integrable representations

An orbit `{σ_{iν}}` of unramified twists is written down with a base point `σ`
(`GGPData.OrbitDatum`).  `OrbitDatum.shift X ν₀` is the same orbit with the base point `σ_{iν₀}`, so
that `(X.shift ν₀).rep ν ≃ X.rep (ν₀ + ν)` (`OrbitDatum.exists_shiftEquiv`).

* `OrbitDatum.shiftSection`: the section `ν ↦ T_{ν₀+ν}` on `X.shift ν₀`; it is smooth if and only if
  `T` is (`isSmoothSection_shiftSection_iff`), and every section is of this form
  (`exists_shiftSection_eq`).
* `OrbitDatum.wavePacket_shiftSection`: the wave packets agree, for `μ(ν₀ + ·)` and `μ`, if `μ` and
  `T` are periodic under the lattice `X.L.dualLattice`.
* `OrbitDatum.exists_shiftEquiv`: so do the operators `T_ν`; with `HasWeakOp.of_equiv`, so do the
  operators of a function.

The proofs are in the compact picture: all the representations of the two orbits act on the spaces
of `i_P^G(σ)` and `i_P^G(σ_{iν₀})`, which `ParIndData.twistEquiv` identifies.

**Three cases.**  `F` is non-archimedean, as in the definitions of `OrbitDatum` and `HasWeakOp`.
Over `ℝ` and `ℂ` the same change of base point is a translation of `i a*_M`, and
`HasWeakOp.of_equiv` is the same with `C^∞` vectors, which a unitary equivalence also preserves.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ContDiff

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- `π(f) = S` is carried to `π'(f) = U S U⁻¹` by a unitary equivalence `U : π ≃ π'`. -/
theorem HasWeakOp.of_equiv {π π' : UnitaryRep ↥d.G} (U : π.H ≃ₗᵢ[ℂ] π'.H)
    (hU : ∀ g v, U (π.ρ g v) = π'.ρ g (U v)) {f : ↥d.G → ℂ} {S : π.H →L[ℂ] π.H}
    {S' : π'.H →L[ℂ] π'.H} (hS : ∀ v, S' (U v) = U (S v)) (h : HasWeakOp π f S) :
    HasWeakOp π' f S' := by
  have hU' (g) (v) : U.symm (π'.ρ g v) = π.ρ g (U.symm v) :=
    U.symm_apply_eq.2 (by rw [hU, U.apply_symm_apply])
  have hs {v} (hv : v ∈ smoothVectors π') : U.symm v ∈ smoothVectors π :=
    map_mem_smoothVectors (A := U.symm.toContinuousLinearEquiv.toContinuousLinearMap) hU' hv
  intro v hv w hw
  have h1 := h _ (hs hv) _ (hs hw)
  have h2 (x y) : ⟪U.symm x, y⟫_ℂ = ⟪x, U y⟫_ℂ := by
    rw [← U.inner_map_map, U.apply_symm_apply]
  simp only [h2, hU, ← hS, U.apply_symm_apply] at h1
  exact h1

/-- **The operator `π(f)` is determined by its coefficients**, as the smooth vectors are dense. -/
theorem HasWeakOp.unique {π : UnitaryRep ↥d.G} {f : ↥d.G → ℂ} {S S' : π.H →L[ℂ] π.H}
    (h : HasWeakOp π f S) (h' : HasWeakOp π f S') : S = S' := by
  have := totallyDisconnectedSpace_subgroup F d.ambient d.G
  have hd := dense_smoothVectors_of_compactOpen
    (fun _ hU => exists_compactOpenSubgroup_subset (G₀ := ↥d.G) _ hU) π
  exact hd.clm_ext_of_inner hd fun v hv w hw => (h v hv w hw).2.symm.trans (h' v hv w hw).2

section Conj

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] (e : E ≃ₗᵢ[ℂ] E')

/-- `S ↦ e S e⁻¹`. -/
private def conjEquiv : (E →L[ℂ] E) ≃A[ℂ] (E' →L[ℂ] E') :=
  e.toContinuousLinearEquiv.conjContinuousAlgEquiv

private theorem conjEquiv_apply (S : E →L[ℂ] E) (v : E) : conjEquiv e S (e v) = e (S v) :=
  congrArg (fun w => e (S w)) (e.symm_apply_apply v)

private theorem conjEquiv_comp (S S' : E →L[ℂ] E) :
    conjEquiv e (S ∘L S') = conjEquiv e S ∘L conjEquiv e S' := map_mul (conjEquiv e) S S'

private theorem contDiff_conjEquiv_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → E →L[ℂ] E} (ν₀ : V) :
    ContDiff ℝ ∞ (fun ν => conjEquiv e (T (ν₀ + ν))) ↔ ContDiff ℝ ∞ T := by
  have hd (Φ : (E →L[ℂ] E) ≃A[ℂ] (E' →L[ℂ] E')) : ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm :=
    ⟨(Φ.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).contDiff,
      (Φ.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).contDiff⟩
  refine ⟨fun h => ?_, fun h => (hd _).1.comp (h.comp (contDiff_const.add contDiff_id))⟩
  have h2 := (hd (conjEquiv e)).2.comp (h.comp (contDiff_id.sub (contDiff_const (c := ν₀))))
  simpa only [Function.comp_def, add_sub_cancel, id, ContinuousAlgEquiv.symm_apply_apply] using h2

end Conj

namespace GGPData

namespace ParIndData

/-! ## 1. Two data with the same representations up to a shift

`D` and `D'` are two inducing data with the same Levi subgroup, and `e` is a unitary map between the
spaces of `i_P^G(σ)` and `i_P^G(σ')` that carries `π_{ν₀+ν}` to `π'_ν` in the compact pictures. -/

section Shift

variable {D D' : d.ParIndData} {L : d.ReducedLeviDatum} {hL : d.IsLevi D.FW D.FV L.M}
  {hL' : d.IsLevi D'.FW D'.FV L.M} {ν₀ : L.aMDual} (e : (d.parInd D).H ≃ₗᵢ[ℂ] (d.parInd D').H)

variable {T : L.aMDual → (d.parInd D).H →L[ℂ] (d.parInd D).H}

variable (he : ∀ ν g, D'.compactRho L hL' ν g = conjEquiv e (D.compactRho L hL (ν₀ + ν) g))
include he

private theorem isBiInvariantSection_conj_iff {K' : Subgroup ↥d.G} :
    D'.IsBiInvariantSection L hL' K' (fun ν => conjEquiv e (T (ν₀ + ν))) ↔
      D.IsBiInvariantSection L hL K' T := by
  rw [← isBiInvariantSectionOn_univ, ← isBiInvariantSectionOn_univ, isBiInvariantSectionOn_iff,
    isBiInvariantSectionOn_iff]
  have h (ν k) : (D'.compactRho L hL' ν k ∘L conjEquiv e (T (ν₀ + ν)) = conjEquiv e (T (ν₀ + ν)) ∧
      conjEquiv e (T (ν₀ + ν)) ∘L D'.compactRho L hL' ν k = conjEquiv e (T (ν₀ + ν))) ↔
      (D.compactRho L hL (ν₀ + ν) k ∘L T (ν₀ + ν) = T (ν₀ + ν) ∧
        T (ν₀ + ν) ∘L D.compactRho L hL (ν₀ + ν) k = T (ν₀ + ν)) := by
    rw [he, ← conjEquiv_comp, ← conjEquiv_comp, EmbeddingLike.apply_eq_iff_eq,
      EmbeddingLike.apply_eq_iff_eq]
  simp only [h]
  exact ⟨fun h ν _ => by simpa only [add_sub_cancel] using h (ν - ν₀) trivial,
    fun h ν _ => h (ν₀ + ν) trivial⟩

private theorem isIntertwiningInvariant_conj_iff :
    D'.IsIntertwiningInvariant L hL' (fun ν => conjEquiv e (T (ν₀ + ν))) ↔
      D.IsIntertwiningInvariant L hL T := by
  rw [← isIntertwiningInvariantOn_univ, ← isIntertwiningInvariantOn_univ,
    isIntertwiningInvariantOn_iff, isIntertwiningInvariantOn_iff]
  have h (ν ν' B) : ((∀ g, conjEquiv e B ∘L D'.compactRho L hL' ν g =
      D'.compactRho L hL' ν' g ∘L conjEquiv e B) →
        conjEquiv e B ∘L conjEquiv e (T (ν₀ + ν)) = conjEquiv e (T (ν₀ + ν')) ∘L conjEquiv e B) ↔
      ((∀ g, B ∘L D.compactRho L hL (ν₀ + ν) g = D.compactRho L hL (ν₀ + ν') g ∘L B) →
        B ∘L T (ν₀ + ν) = T (ν₀ + ν') ∘L B) := by
    simp only [he, ← conjEquiv_comp, EmbeddingLike.apply_eq_iff_eq]
  simp only [(conjEquiv e).surjective.forall, h]
  exact ⟨fun h ν _ ν' _ => by
    simpa only [add_sub_cancel] using h (ν - ν₀) trivial (ν' - ν₀) trivial,
    fun h ν _ ν' _ => h (ν₀ + ν) trivial (ν₀ + ν') trivial⟩

private theorem wavePacket_conj {μ : L.aMDual → ℝ}
    (hμ : ∀ ν, ∀ γ ∈ L.dualLattice, μ (ν + γ) = μ ν)
    (hT : ∀ ν, ∀ γ ∈ L.dualLattice, T (ν + γ) = T ν) :
    D'.wavePacket L hL' (fun ν => μ (ν₀ + ν)) (fun ν => conjEquiv e (T (ν₀ + ν))) =
      D.wavePacket L hL μ T := by
  let _ : MeasurableSpace L.iaMF := borel L.iaMF
  have _ : BorelSpace L.iaMF := ⟨rfl⟩
  funext g
  let Ψ : L.aMDual → ℂ := fun ν =>
    (μ ν : ℂ) * hilbertTrace (D.compactRho L hL ν g⁻¹ ∘L T ν)
  have hΨ (ν) (γ) (hγ : γ ∈ L.dualLattice) : Ψ (ν + γ) = Ψ ν := by
    simp only [Ψ, hμ ν γ hγ, compactRho_add_of_mem hγ, hT ν γ hγ]
  have h1 (q : L.iaMF) : Ψ (ν₀ + q.out) = Ψ (QuotientAddGroup.mk ν₀ + q).out := by
    obtain ⟨γ, hγ⟩ := QuotientAddGroup.mk_out_eq_add L.dualLattice (ν₀ + q.out)
    rw [← hΨ _ γ γ.property, ← hγ, QuotientAddGroup.mk_add, QuotientAddGroup.out_eq']
  have h2 : D.wavePacket L hL μ T g = ∫ q : L.iaMF, Ψ q.out ∂Measure.addHaar :=
    integral_congr_ae (.of_forall fun q => by simp only [Ψ, hilbertTrace_twistConj])
  rw [h2, ← integral_add_left_eq_self _ (QuotientAddGroup.mk ν₀ : L.iaMF)]
  refine integral_congr_ae (.of_forall fun q => ?_)
  beta_reduce
  rw [← h1, hilbertTrace_twistConj, he]
  refine congrArg _ (Eq.trans ?_ (hilbertTrace_conj e.toContinuousLinearEquiv _))
  exact congrArg hilbertTrace (conjEquiv_comp e _ _).symm

variable (L hL hL' ν₀) in
omit he in
/-- The unitary equivalence `π_{ν₀+ν} ≃ π'_ν`. -/
private def repEquiv (ν : L.aMDual) : (d.parInd (D.unramTwist L hL (ν₀ + ν))).H ≃ₗᵢ[ℂ]
    (d.parInd (D'.unramTwist L hL' ν)).H :=
  ((D.twistEquiv L hL (ν₀ + ν)).symm.trans e).trans (D'.twistEquiv L hL' ν)

omit he in
private theorem repEquiv_twistEquiv (ν : L.aMDual) (v : (d.parInd D).H) :
    repEquiv L hL hL' ν₀ e ν (D.twistEquiv L hL (ν₀ + ν) v) = D'.twistEquiv L hL' ν (e v) :=
  congrArg (fun w => D'.twistEquiv L hL' ν (e w))
    ((D.twistEquiv L hL (ν₀ + ν)).symm_apply_apply v)

private theorem repEquiv_ρ (ν : L.aMDual) (g : ↥d.G)
    (v : (d.parInd (D.unramTwist L hL (ν₀ + ν))).H) :
    repEquiv L hL hL' ν₀ e ν ((d.parInd (D.unramTwist L hL (ν₀ + ν))).ρ g v) =
      (d.parInd (D'.unramTwist L hL' ν)).ρ g (repEquiv L hL hL' ν₀ e ν v) := by
  obtain ⟨v, rfl⟩ := (D.twistEquiv L hL (ν₀ + ν)).surjective v
  rw [← twistEquiv_compactRho, repEquiv_twistEquiv, repEquiv_twistEquiv, ← twistEquiv_compactRho,
    he, conjEquiv_apply]

omit he in
private theorem twistConj_conj (ν : L.aMDual) (v : (d.parInd (D.unramTwist L hL (ν₀ + ν))).H) :
    D'.twistConj L hL' ν (conjEquiv e (T (ν₀ + ν))) (repEquiv L hL hL' ν₀ e ν v) =
      repEquiv L hL hL' ν₀ e ν (D.twistConj L hL (ν₀ + ν) (T (ν₀ + ν)) v) := by
  obtain ⟨v, rfl⟩ := (D.twistEquiv L hL (ν₀ + ν)).surjective v
  rw [repEquiv_twistEquiv, twistConj_apply, twistConj_apply, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply, repEquiv_twistEquiv, conjEquiv_apply]

end Shift

/-- **`π_{ν₀+ν}` in the compact pictures of `σ` and of `σ_{iν₀}`.** -/
private theorem compactRho_unramTwist (D : d.ParIndData) (L : d.ReducedLeviDatum)
    (hL : d.IsLevi D.FW D.FV L.M) (ν₀ ν : L.aMDual) (g : ↥d.G) :
    (D.unramTwist L hL ν₀).compactRho L hL ν g =
      conjEquiv (D.twistEquiv L hL ν₀) (D.compactRho L hL (ν₀ + ν) g) := by
  refine (D.unramTwist L hL ν₀).rho_ext fun f => ?_
  obtain ⟨f, rfl⟩ := (D.twistPre L hL ν₀).surjective f
  refine ((D.unramTwist L hL ν₀).compactRho_coe L hL ν g _).trans ?_
  refine Eq.trans ?_ ((congrArg _ (D.twistEquiv_coe L hL ν₀ f)).symm.trans
    ((conjEquiv_apply (D.twistEquiv L hL ν₀) _ _).trans
      ((congrArg (D.twistEquiv L hL ν₀) (D.compactRho_coe L hL (ν₀ + ν) g f)).trans
        (D.twistEquiv_coe L hL ν₀ _)))).symm
  refine congrArg _ (Subtype.ext (funext fun x => ?_))
  change (D.twistFun L hL ν x)⁻¹ • D.twistFun L hL ν (x * g) •
      D.twistFun L hL ν₀ (x * g) • D.toFun f (x * g) =
    D.twistFun L hL ν₀ x • (D.twistFun L hL (ν₀ + ν) x)⁻¹ •
      D.twistFun L hL (ν₀ + ν) (x * g) • D.toFun f (x * g)
  simp only [twistFun_add, smul_smul, mul_inv]
  congr 1
  rw [mul_assoc, ← mul_assoc (D.twistFun L hL ν₀ x), mul_inv_cancel, one_mul,
    mul_comm (D.twistFun L hL ν₀ (x * g))]

end ParIndData

/-! ## 2. Orbits -/

namespace OrbitDatum

variable (X : d.OrbitDatum) (ν₀ : X.L.aMDual)

/-- **The same orbit with base point `σ_{iν₀}`.** -/
abbrev shift : d.OrbitDatum where
  L := X.L
  D := X.D.unramTwist X.L X.hL ν₀
  hL := X.hL
  K₀ := X.K₀
  isSpecial := X.isSpecial
  K_eq := X.K_eq
  isSquareIntegrable := ParIndData.isSquareIntegrable_leviRep_unramTwist X.isSquareIntegrable ν₀

/-- The section `ν ↦ T_{ν₀+ν}` on the orbit with base point `σ_{iν₀}`. -/
def shiftSection (T : X.Section) : (X.shift ν₀).Section :=
  fun ν : X.L.aMDual => X.D.twistConj X.L X.hL ν₀ (T (ν₀ + ν))

theorem exists_shiftSection_eq (T : (X.shift ν₀).Section) : ∃ T₀, X.shiftSection ν₀ T₀ = T := by
  let Φ := conjEquiv (X.D.twistEquiv X.L X.hL ν₀)
  refine ⟨fun ν => Φ.symm (T (ν - ν₀)), funext fun ν : X.L.aMDual => ?_⟩
  refine (Φ.apply_symm_apply _).trans ?_
  rw [add_sub_cancel_left]

/-- **The smooth sections do not depend on the base point.** -/
theorem isSmoothSection_shiftSection_iff {T : X.Section} :
    (X.shift ν₀).IsSmoothSection (X.shiftSection ν₀ T) ↔ X.IsSmoothSection T := by
  have he := X.D.compactRho_unramTwist X.L X.hL ν₀
  have h1 := contDiff_conjEquiv_iff (T := T) (X.D.twistEquiv X.L X.hL ν₀) ν₀
  have h2 (K') := ParIndData.isBiInvariantSection_conj_iff (T := T) (K' := K') _ he
  have h3 := ParIndData.isIntertwiningInvariant_conj_iff (T := T) _ he
  exact ⟨fun h => ⟨h1.1 h.contDiff, h.isBiInvariant.imp fun K' hK' => ⟨hK'.1, (h2 K').1 hK'.2⟩,
      h3.1 h.isIntertwiningInvariant⟩,
    fun h => ⟨h1.2 h.contDiff, h.isBiInvariant.imp fun K' hK' => ⟨hK'.1, (h2 K').2 hK'.2⟩,
      h3.2 h.isIntertwiningInvariant⟩⟩

/-- **The wave packets do not depend on the base point**, for a function `μ` and a section `T` that
are periodic under the lattice `X.L.dualLattice` (as an intertwining-invariant section is, by
`IsIntertwiningInvariant.map_add`): the integral is over `i a*_M` modulo this lattice. -/
theorem wavePacket_shiftSection {μ : X.L.aMDual → ℝ}
    (hμ : ∀ ν, ∀ γ ∈ X.L.dualLattice, μ (ν + γ) = μ ν) {T : X.Section}
    (hT : ∀ ν, ∀ γ ∈ X.L.dualLattice, T (ν + γ) = T ν) :
    (X.shift ν₀).wavePacket (fun ν : X.L.aMDual => μ (ν₀ + ν)) (X.shiftSection ν₀ T) =
      X.wavePacket μ T :=
  ParIndData.wavePacket_conj _ (X.D.compactRho_unramTwist X.L X.hL ν₀) hμ hT

/-- **The operators do not depend on the base point**: `π_{ν₀+ν}` is equivalent to the
representation attached to `ν` and the base point `σ_{iν₀}`, by a unitary map that carries
`T_{ν₀+ν}` to the operator of `X.shiftSection ν₀ T`. -/
theorem exists_shiftEquiv (ν : X.L.aMDual) :
    ∃ U : (X.rep (ν₀ + ν)).H ≃ₗᵢ[ℂ] ((X.shift ν₀).rep ν).H,
      (∀ g v, U ((X.rep (ν₀ + ν)).ρ g v) = ((X.shift ν₀).rep ν).ρ g (U v)) ∧
      ∀ T v, (X.shift ν₀).op (X.shiftSection ν₀ T) ν (U v) = U (X.op T (ν₀ + ν) v) :=
  ⟨ParIndData.repEquiv X.L X.hL (X.shift ν₀).hL ν₀ (X.D.twistEquiv X.L X.hL ν₀) ν,
    ParIndData.repEquiv_ρ _ (X.D.compactRho_unramTwist X.L X.hL ν₀) ν,
    fun _ => ParIndData.twistConj_conj _ ν⟩

end OrbitDatum

end GGPData

end GSpinGGP
