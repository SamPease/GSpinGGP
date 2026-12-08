/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DescentLocalSpan
import GSpinGGP.TraceFormula.DescentSplit
import GSpinGGP.TraceFormula.MGeomGluing
import GSpinGGP.TraceFormula.LieS2

/-!
# Gluing the local finite decompositions of descended quasi-characters

Thesis Prop 12.1.1(i), proof of (12.1.6)–(12.1.7); Beuzart-Plessis, Astérisque 418, proof of
Prop 11.2.1, (11.2.10).

* `germ_eq_sum_of_eqOn`: if `θ = ∑ a_i θ_i` on the regular points of an open neighbourhood of a
  semisimple `x`, and all of them have local expansions at `x`, then
  `c_{θ,O}(x) = ∑ a_i c_{θ_i,O}(x)` (uniqueness of the local expansion).
* `mGeomS_eq_sum_of_germ_eq_rep`: `m_{geom,s}` is determined by the germs at the points `t` whose
  torus is the chosen representative of its class.
* `GGPData.exists_local_data_fixEmbed_mul`: the finite decomposition of
  `exists_local_finite_span_fixEmbed_mul` near one point `(h', q₀)`, `h'` semisimple.
* `GGPData.exists_global_germ_split`: finitely many `θ'_i ∈ QC(G'_x(F), χ')` and integrable
  `w_S a_i` with the germs of `1_{ω'} θ(ι(·) diag b)` equal to `∑ a_i(q) c_{θ'_i}` (compactness of
  `T'(F)/A'(F) × S(F)/A(F)` and a refinement into atoms).
* `GGPData.descentMGeomSplit`: the finite-span hypothesis `DescentMGeomSplit` holds.
* `S1_proved`: step (S1) of Thesis Prop 12.1.1(i).
* `tendsto_mGeomS_of_mem_QC_of_descent`: Thesis Prop 12.1.1(i), (12.1.4), the limit
  `lim_{s → 0⁺} m_{geom,s}(θ)` exists for `θ ∈ QC(G(F), χ)`.
-/

noncomputable section

open MeasureTheory Topology Filter

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (ψ : NontrivialAddChar F) (d : GGPData F)

/-- **Germs are local and linear**: if `θ = ∑_{i ∈ s} a_i θ_i` on the regular elements of an open
`Ω ∋ x`, `x` semisimple, and `θ`, `θ_i` have local expansions at `x`, then
`c_{θ,O}(x) = ∑ a_i c_{θ_i,O}(x)` (`germ_eq_zero_of_eqOn_zero_of_mem`, `germ_add`, `germ_smul`,
`germ_finset_sum`). -/
theorem germ_eq_sum_of_eqOn {ι : Type*} (s : Finset ι) {θ : ↥d.G → ℂ} {θ' : ι → ↥d.G → ℂ}
    (a : ι → ℂ) {x : ↥d.G} (hx : IsSS F ((x : d.ambientˣ) : d.ambient))
    (hθ : ∃ c, HasGermExpansion d.G d.lie d.bilin ψ θ x c)
    (hθ' : ∀ i ∈ s, ∃ c, HasGermExpansion d.G d.lie d.bilin ψ (θ' i) x c)
    {Ω : Set ↥d.G} (hΩ : IsOpen Ω) (hxΩ : x ∈ Ω)
    (heq : Set.EqOn θ (∑ i ∈ s, a i • θ' i) (Ω ∩ regularSet d.G d.lie))
    (O : NilOrbit (grpCentralizer d.G x) (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) :
    germ d.G d.lie d.bilin ψ θ x O = ∑ i ∈ s, a i * germ d.G d.lie d.bilin ψ (θ' i) x O := by
  by_cases hO : O ∈ NilReg (grpCentralizer d.G x)
      (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))
  · have hsm : ∀ i ∈ s, ∃ c, HasGermExpansion d.G d.lie d.bilin ψ (a i • θ' i) x c :=
      fun i hi => by
        obtain ⟨c, hc⟩ := hθ' i hi
        exact ⟨_, hasGermExpansion_smul d ψ (a i) hc⟩
    obtain ⟨cS, hS⟩ := exists_hasGermExpansion_finset_sum d ψ s _ hsm
    obtain ⟨c, hc⟩ := hθ
    have hsplit : θ = (θ + (-1 : ℂ) • ∑ i ∈ s, a i • θ' i) + ∑ i ∈ s, a i • θ' i := by
      ext g; simp
    have h0 : germ d.G d.lie d.bilin ψ (θ + (-1 : ℂ) • ∑ i ∈ s, a i • θ' i) x O = 0 :=
      germ_eq_zero_of_eqOn_zero_of_mem ψ d hΩ (fun g hg => by simp [heq hg]) hxΩ hx O
    rw [hsplit, germ_add d ψ hx ⟨_, hasGermExpansion_add d ψ hc (hasGermExpansion_smul d ψ _ hS)⟩
      ⟨_, hS⟩ hO, h0, zero_add, germ_finset_sum d ψ s _ hx hsm hO]
    exact Finset.sum_congr rfl fun i hi => germ_smul d ψ hx (a i) (hθ' i hi) hO
  · simp [germ_of_not_mem hO]

/-- `m_{geom,s}(θ) = ∑ a_i m_{geom,s}(θ_i)` for `s > 0` as soon as the germs satisfy
`c_{θ,O_t}(t) = ∑ a_i c_{θ_i,O_t}(t)` at the points `t ∈ Γ(G,H)` whose torus is the chosen
representative of its class (only these enter `m_{geom,s}`; compare `mGeomS_eq_sum_of_germ_eq`). -/
theorem mGeomS_eq_sum_of_germ_eq_rep {ι : Type*} [Fintype ι] {θ : ↥d.G → ℂ}
    {χ : ι → CentralCharOn d} {θ' : ι → ↥d.G → ℂ} (hθ' : ∀ i, θ' i ∈ QC d (χ i)) (a : ι → ℂ)
    (h : ∀ (c : GammaClass d) (t : ↥(GSpin d.QW)), d.IsGammaElt t →
      d.torusOf t = (Quot.out c).1 →
      germ d.G d.lie d.bilin ψ θ (d.diag t) (orbitChoice d t) =
        ∑ i, a i * germ d.G d.lie d.bilin ψ (θ' i) (d.diag t) (orbitChoice d t))
    {s : ℝ} (hs : 0 < s) :
    mGeomS ψ d θ s = ∑ i, a i * mGeomS ψ d (θ' i) s := by
  have hpt : ∀ (c : GammaClass d) (t : ↥(GSpin d.QW)),
      gammaIntegrand ψ d θ (Quot.out c).1 s t =
        ∑ i, a i * gammaIntegrand ψ d (θ' i) (Quot.out c).1 s t := by
    intro c t
    unfold gammaIntegrand
    split_ifs with ht
    · rw [h c t ht.1 ht.2, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · simp
  have hT : ∀ c : GammaClass d, torusIntegral ψ d θ (Quot.out c).1 s =
      ∑ i, a i * torusIntegral ψ d (θ' i) (Quot.out c).1 s := by
    intro c
    unfold torusIntegral
    let _ : MeasurableSpace (d.TorusQuot (Quot.out c).1) := borel _
    have _ : BorelSpace (d.TorusQuot (Quot.out c).1) := ⟨rfl⟩
    simp only [hpt c]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · intro i _
      exact (isTorusIntegrable_of_mem_QC ψ d (hθ' i) _ hs).const_mul (a i)
  have := finite_gammaClass d
  let _ : Fintype (GammaClass d) := Fintype.ofFinite _
  unfold mGeomS
  simp only [tsum_fintype, hT, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
  ring

/-- A finite intersection of invariant clopen sets is invariant clopen. -/
theorem IsInvariantClopen.iInter {ι : Type*} [Finite ι] {Ω : ι → Set ↥d.G}
    (h : ∀ i, IsInvariantClopen d (Ω i)) : IsInvariantClopen d (⋂ i, Ω i) :=
  ⟨isOpen_iInter_of_finite fun i => (h i).1, isClosed_iInter fun i => (h i).2.1,
    fun k g hg => Set.mem_iInter.2 fun i => (h i).2.2.1 k g (Set.mem_iInter.1 hg i),
    fun a g hg => Set.mem_iInter.2 fun i => (h i).2.2.2 a g (Set.mem_iInter.1 hg i)⟩

namespace GGPData

section Glue

variable {d} {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

local notation "d'" => d.restrictFix x hx

/-- **Local data at one point** `(h', q₀)`, `h'` semisimple: an invariant clopen `Ω'₀ ∋ h'`, an
open `V₀ ∋ q₀` and the finite decomposition of `exists_local_finite_span_fixEmbed_mul` on the
regular points of `Ω'₀ ∩ ω'`, for `out q ∈ U ∩ Γ(G,H)`, `q ∈ V₀`.  When `h' ∉ ω'` or
`out q₀ ∉ U` the decomposition is empty (`Ω'₀ = G'_x ∖ ω'`, resp. `V₀` misses `U`). -/
theorem exists_local_data_fixEmbed_mul (ψ : NontrivialAddChar F)
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (hW' : ¬ IsHypPlane (d').QW) (hV' : ¬ IsHypPlane (d').QV)
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    {ω' : Set ↥(d').G} (hω' : IsInvariantClopen (d') ω')
    {U : Set ↥(GSpin d.QW)} (hUcl : IsClosed U)
    (hUsc : ∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U)
    (hUfix : ∀ u ∈ U, u ∈ d.torusOf x → fixedSub u = fixedSub x)
    (hcent : ∀ g' ∈ ω', ∀ u ∈ U, u ∈ d.torusOf x → ∀ g : ↥d.G,
      g * (d.fixEmbed hx g' * d.diag u) = (d.fixEmbed hx g' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (S : d.TxGammaTorus x U) (h' : ↥(d').G)
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient))
    (q₀ : d.TorusQuot S.val) :
    ∃ (Ω'₀ : Set ↥(d').G) (V₀ : Set (d.TorusQuot S.val))
      (k : ℕ) (v : Fin k → ↥(GSpin d.QW))
      (σ : Fin k → Finset ↥(d').G) (β : Fin k → ↥(d').G → ℂ),
      IsInvariantClopen (d') Ω'₀ ∧ h' ∈ Ω'₀ ∧ IsOpen V₀ ∧ q₀ ∈ V₀ ∧
      (∀ j, v j ∈ U ∧ v j ∈ S.val ∧ d.IsGammaElt (v j)) ∧
      (∀ j, ∀ y ∈ σ j, y ∈ ω' ∧ y ∈ regularSet (d').G (d').lie) ∧
      ∀ q ∈ V₀,
        ((Quotient.out q : ↥S.val) : ↥(GSpin d.QW)) ∈ U →
        d.IsGammaElt (Quotient.out q : ↥S.val) →
        ∀ g' ∈ Ω'₀, g' ∈ ω' → g' ∈ regularSet (d').G (d').lie →
          θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥S.val)) =
            ∑ j : Fin k,
              (∑ y ∈ σ j, β j y * θ (d.fixEmbed hx y * d.diag (Quotient.out q : ↥S.val))) *
                θ (d.fixEmbed hx g' * d.diag (v j)) := by
  by_cases hh' : h' ∈ ω'
  · by_cases hq₀ : ((Quotient.out q₀ : ↥S.val) : ↥(GSpin d.QW)) ∈ U
    · obtain ⟨Ω'₀, V₀, k, v, σ, β, hΩ, hsub, hh, hV, hq, hv, hσ, hid⟩ :=
        d.exists_local_finite_span_fixEmbed_mul hx ψ hxss hW' hV' hθ hω' hUfix hcent S h' hh' hss
          q₀ hq₀
      exact ⟨Ω'₀, V₀, k, v, σ, β, hΩ, hh, hV, hq, hv,
        fun j y hy => ⟨hsub (hσ j y hy).1, (hσ j y hy).2⟩,
        fun q hqV hqU hqΓ g' hg' _ hreg => hid q hqV hqU hqΓ g' hg' hreg⟩
    · refine ⟨∅ᶜ, (QuotientGroup.mk : ↥S.val → d.TorusQuot S.val) ''
          {s : ↥S.val | (s : ↥(GSpin d.QW)) ∉ U}, 0, Fin.elim0, Fin.elim0, Fin.elim0,
        (isInvariantClopen_empty (d')).compl, Set.mem_compl (Set.notMem_empty _),
        QuotientGroup.isOpenMap_coe _ (hUcl.isOpen_compl.preimage continuous_subtypeVal),
        ⟨Quotient.out q₀, hq₀, QuotientGroup.out_eq' q₀⟩, fun j => j.elim0, fun j => j.elim0, ?_⟩
      rintro q ⟨s, hs, rfl⟩ hqU - g' - - -
      exfalso
      have heq : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk s : d.TorusQuot S.val)) :
          d.TorusQuot S.val) = QuotientGroup.mk s := QuotientGroup.out_eq' _
      rw [QuotientGroup.eq] at heq
      obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp heq
      refine hs ?_
      have e : (s : ↥(GSpin d.QW)) =
          ((Quotient.out (QuotientGroup.mk s : d.TorusQuot S.val) : ↥S.val) : ↥(GSpin d.QW)) *
            scalarGSpin d.QW c := by
        rw [hc]; simp
      rw [e]
      exact hUsc _ hqU c
  · exact ⟨ω'ᶜ, Set.univ, 0, Fin.elim0, Fin.elim0, Fin.elim0, hω'.compl, hh', isOpen_univ,
      Set.mem_univ _, fun j => j.elim0, fun j => j.elim0,
      fun q _ _ _ g' hg' hg'ω _ => absurd hg'ω hg'⟩

open Classical in
/-- **Gluing the local decompositions** (Thesis Prop 12.1.1(i), proof of (12.1.6)–(12.1.7);
BP Astérisque 418, proof of Prop 11.2.1, (11.2.10)): for a `Γ`-torus `S ≤ T_x` there are finitely
many `θ'_i ∈ QC(G'_x(F), χ')` and functions `a_i` on `S(F)/A(F)` with `w_S a_i` integrable such that
for `b = out q ∈ U ∩ Γ(G,H)` with `T_b = S`, the germs of `1_{ω'} θ(ι(·) diag b)` at every
`t' ∈ Γ(G'_x, H'_x)` on a representative torus are `∑ a_i(q)` times those of `θ'_i`.  Proof:
`exists_local_data_fixEmbed_mul` at every point of the compact `T'(F)/A'(F) × S(F)/A(F)`, for each
of the finitely many classes of tori `T'` of `Γ(G'_x, H'_x)`; a finite subcover; the atoms of the
finite Boolean algebras generated by the invariant clopen sets on `G'_x(F)` and by the open sets on
`S(F)/A(F)`; `germ_eq_sum_of_eqOn`. -/
theorem exists_global_germ_split (ψ : NontrivialAddChar F)
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (hW' : ¬ IsHypPlane (d').QW) (hV' : ¬ IsHypPlane (d').QV)
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    {ω' : Set ↥(d').G} (hω' : IsInvariantClopen (d') ω')
    {U : Set ↥(GSpin d.QW)} (hUcl : IsClosed U)
    (hUoT : IsOpen (Subtype.val ⁻¹' U : Set ↥(d.torusOf x)))
    (hUsc : ∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U)
    (hUfix : ∀ u ∈ U, u ∈ d.torusOf x → fixedSub u = fixedSub x)
    (hdom : ∀ g' ∈ ω', ∀ u ∈ U, u ∈ d.torusOf x →
      (∀ g : ↥d.G, g * (d.fixEmbed hx g' * d.diag u) = (d.fixEmbed hx g' * d.diag u) * g →
        g * d.diag x = d.diag x * g) ∧
      weylDisc d.lie ((d.fixEmbed hx g' * d.diag u : ↥d.G) : d.ambientˣ) =
        weylDisc (d').lie ((g' : ↥(d').G) : (d').ambientˣ) *
          weylDisc d.lie ((d.diag u : ↥d.G) : d.ambientˣ))
    (S : d.TxGammaTorus x U) :
    letI : MeasurableSpace (d.TorusQuot S.val) := borel _
    haveI : BorelSpace (d.TorusQuot S.val) := ⟨rfl⟩
    ∃ (n : ℕ) (θ' : Fin n → ↥(d').G → ℂ) (a : Fin n → d.TorusQuot S.val → ℂ),
      (∀ i, θ' i ∈ QC (d') (χ.restrictFix hx hW' hV')) ∧
      (∀ i, Integrable (fun q : d.TorusQuot S.val =>
        (if ((Quotient.out q : ↥S.val) : ↥(GSpin d.QW)) ∈ U ∧
            d.IsGammaElt (Quotient.out q : ↥S.val) ∧
            d.torusOf (Quotient.out q : ↥S.val) = S.val then
          (Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥S.val) : ↥d.G) :
            d.ambientˣ)) : ℂ)
        else 0) * a i q) (probHaar (d.TorusQuot S.val))) ∧
      ∀ q : d.TorusQuot S.val,
        ((Quotient.out q : ↥S.val) : ↥(GSpin d.QW)) ∈ U →
        d.IsGammaElt (Quotient.out q : ↥S.val) →
        ∀ (c : GammaClass (d')) (t' : ↥(GSpin (d').QW)), (d').IsGammaElt t' →
          (d').torusOf t' = (Quot.out c).1 →
          germ (d').G (d').lie (d').bilin ψ
              (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥S.val)))
              ((d').diag t') (orbitChoice (d') t') =
            ∑ i, a i q *
              germ (d').G (d').lie (d').bilin ψ (θ' i) ((d').diag t') (orbitChoice (d') t') := by
  let _ : MeasurableSpace (d.TorusQuot S.val) := borel _
  have _ : BorelSpace (d.TorusQuot S.val) := ⟨rfl⟩
  have hcent : ∀ g' ∈ ω', ∀ u ∈ U, u ∈ d.torusOf x → ∀ g : ↥d.G,
      g * (d.fixEmbed hx g' * d.diag u) = (d.fixEmbed hx g' * d.diag u) * g →
      g * d.diag x = d.diag x * g := fun g' hg' u hu huT => (hdom g' hg' u hu huT).1
  -- local data at every point
  have hssT : ∀ (c : GammaClass (d')) (r : ↥(Quot.out c).1),
      IsSS F (((((d').diag (r : ↥(GSpin (d').QW))) : ↥(d').G) : (d').ambientˣ) :
        (d').ambient) := fun c r => by
    obtain ⟨y, hy, hyT⟩ := (Quot.out c).2
    exact isSS_diag_of_isSS (d') (isSS_of_mem_torusOf (d') hy (by rw [hyT]; exact r.2))
  choose Ωd Vd kd vd σd βd hΩd hhd hVd hqd hvd hσd hid using
    fun (c : GammaClass (d')) (r : ↥(Quot.out c).1) (q₀ : d.TorusQuot S.val) =>
      d.exists_local_data_fixEmbed_mul hx ψ hxss hW' hV' hθ hω' hUcl hUsc hUfix hcent S
        ((d').diag (r : ↥(GSpin (d').QW))) (hssT c r) q₀
  have hdiag' : Continuous (d').diag :=
    (d').continuous_pair.comp (continuous_id.prodMk (d').continuous_incl)
  have hcpt : CompactSpace (d.TorusQuot S.val) := d.compactSpace_txGammaTorus S
  have hcen : ∀ (b : ↥(d').AG) (z : ↥(d').G), z * (b : ↥(d').G) = (b : ↥(d').G) * z :=
    fun b z => Subgroup.mem_center_iff.mp ((d').AG_le_center b.2) z
  -- one class of tori: a finite subcover
  have hfin : ∀ c : GammaClass (d'), ∃ u : Finset (↥(Quot.out c).1 × d.TorusQuot S.val),
      ∀ (t' : ↥(Quot.out c).1) (q : d.TorusQuot S.val), ∃ m ∈ u,
        (d').diag (t' : ↥(GSpin (d').QW)) ∈ Ωd c m.1 m.2 ∧ q ∈ Vd c m.1 m.2 := by
    intro c
    obtain ⟨y, hy, hyT⟩ := (Quot.out c).2
    have : CompactSpace ((d').TorusQuot (Quot.out c).1) := by rw [← hyT]; exact hy.2.2
    let O : ↥(Quot.out c).1 × d.TorusQuot S.val →
        Set ((d').TorusQuot (Quot.out c).1 × d.TorusQuot S.val) := fun m =>
      ((QuotientGroup.mk : ↥(Quot.out c).1 → (d').TorusQuot (Quot.out c).1) ''
        {r' : ↥(Quot.out c).1 | (d').diag (r' : ↥(GSpin (d').QW)) ∈ Ωd c m.1 m.2}) ×ˢ
        Vd c m.1 m.2
    have hO : ∀ m, IsOpen (O m) := fun m =>
      (QuotientGroup.isOpenMap_coe _ ((hΩd c m.1 m.2).1.preimage
        (hdiag'.comp continuous_subtypeVal))).prod (hVd c m.1 m.2)
    have hcov : (Set.univ : Set ((d').TorusQuot (Quot.out c).1 × d.TorusQuot S.val)) ⊆
        ⋃ m, O m := by
      rintro ⟨p, q⟩ -
      induction p using QuotientGroup.induction_on with
      | H r => exact Set.mem_iUnion.2 ⟨(r, q), ⟨r, hhd c r q, rfl⟩, hqd c r q⟩
    obtain ⟨u, hu⟩ := isCompact_univ.elim_finite_subcover O hO hcov
    refine ⟨u, fun t' q => ?_⟩
    have hm := hu (Set.mem_univ ((QuotientGroup.mk t' : (d').TorusQuot (Quot.out c).1), q))
    rw [Set.mem_iUnion₂] at hm
    obtain ⟨m, hmu, ⟨r'', hr'', heq⟩, hqm⟩ := hm
    rw [QuotientGroup.eq] at heq
    obtain ⟨c', hc'⟩ := Subgroup.mem_subgroupOf.mp heq
    have ht' : (t' : ↥(GSpin (d').QW)) = (r'' : ↥(GSpin (d').QW)) * scalarGSpin (d').QW c' := by
      rw [hc']; simp
    have hAc : (d').diag (scalarGSpin (d').QW c') ∈ (d').AG := (d').AGH_le_AG ⟨c', rfl⟩
    have hdt : (d').diag (t' : ↥(GSpin (d').QW)) =
        ((⟨_, hAc⟩ : ↥(d').AG) : ↥(d').G) * (d').diag (r'' : ↥(GSpin (d').QW)) := by
      rw [ht', map_mul, hcen ⟨_, hAc⟩]
    refine ⟨m, hmu, ?_, hqm⟩
    rw [hdt]
    exact (hΩd c m.1 m.2).2.2.2 _ _ hr''
  choose u hu using hfin
  have := finite_gammaClass (d')
  let _ : Fintype (GammaClass (d')) := Fintype.ofFinite _
  -- the finitely many pieces of data
  let M := Σ c : GammaClass (d'), ↥(u c)
  let _ : Fintype M := inferInstanceAs (Fintype (Σ c : GammaClass (d'), ↥(u c)))
  let ΩM : M → Set ↥(d').G := fun m => Ωd m.1 m.2.1.1 m.2.1.2
  let VM : M → Set (d.TorusQuot S.val) := fun m => Vd m.1 m.2.1.1 m.2.1.2
  let kM : M → ℕ := fun m => kd m.1 m.2.1.1 m.2.1.2
  let vM : (m : M) → Fin (kM m) → ↥(GSpin d.QW) := fun m => vd m.1 m.2.1.1 m.2.1.2
  let σM : (m : M) → Fin (kM m) → Finset ↥(d').G := fun m => σd m.1 m.2.1.1 m.2.1.2
  let βM : (m : M) → Fin (kM m) → ↥(d').G → ℂ := fun m => βd m.1 m.2.1.1 m.2.1.2
  -- atoms
  let A : (M → Bool) → Set ↥(d').G := fun s => ⋂ m, if s m then ΩM m else (ΩM m)ᶜ
  let B : (M → Bool) → Set (d.TorusQuot S.val) := fun τ => ⋂ m, if τ m then VM m else (VM m)ᶜ
  have hA : ∀ s, IsInvariantClopen (d') (A s) := fun s =>
    IsInvariantClopen.iInter (d') fun m => by
      by_cases h : s m = true
      · rw [ite_eq_left h]; exact hΩd m.1 m.2.1.1 m.2.1.2
      · rw [ite_eq_right h]; exact (hΩd m.1 m.2.1.1 m.2.1.2).compl
  have hB : ∀ τ, MeasurableSet (B τ) := fun τ =>
    MeasurableSet.iInter fun m => by
      by_cases h : τ m = true
      · rw [ite_eq_left h]; exact (hVd m.1 m.2.1.1 m.2.1.2).measurableSet
      · rw [ite_eq_right h]; exact (hVd m.1 m.2.1.1 m.2.1.2).measurableSet.compl
  have memA : ∀ g s, g ∈ A s ↔ s = fun m => decide (g ∈ ΩM m) := by
    intro g s
    simp only [A, Set.mem_iInter]
    constructor
    · intro h
      funext m
      have hm := h m
      cases hsm : s m
      · rw [hsm, ite_eq_right Bool.false_ne_true] at hm; exact (decide_eq_false hm).symm
      · rw [hsm, ite_eq_left rfl] at hm; exact (decide_eq_true hm).symm
    · rintro rfl m
      by_cases hg : g ∈ ΩM m
      · rw [ite_eq_left (decide_eq_true hg)]; exact hg
      · rw [ite_eq_right fun h => hg (of_decide_eq_true h)]; exact hg
  have memB : ∀ q τ, q ∈ B τ ↔ τ = fun m => decide (q ∈ VM m) := by
    intro q τ
    simp only [B, Set.mem_iInter]
    constructor
    · intro h
      funext m
      have hm := h m
      cases hτm : τ m
      · rw [hτm, ite_eq_right Bool.false_ne_true] at hm; exact (decide_eq_false hm).symm
      · rw [hτm, ite_eq_left rfl] at hm; exact (decide_eq_true hm).symm
    · rintro rfl m
      by_cases hq : q ∈ VM m
      · rw [ite_eq_left (decide_eq_true hq)]; exact hq
      · rw [ite_eq_right fun h => hq (of_decide_eq_true h)]; exact hq
  -- pairs of atoms inside one piece of the cover
  let P := {p : (M → Bool) × (M → Bool) // ∃ m, p.1 m = true ∧ p.2 m = true}
  choose mP hmP using fun p : P => p.2
  let _ : DecidableEq M := Classical.decEq _
  let _ : Fintype P := Subtype.fintype _
  let ι := Σ p : P, Fin (kM (mP p))
  let _ : Fintype ι := inferInstanceAs (Fintype (Σ p : P, Fin (kM (mP p))))
  let θ'' : ι → ↥(d').G → ℂ := fun i => (A i.1.1.1).indicator
    (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag (vM (mP i.1) i.2)))
  let a'' : ι → d.TorusQuot S.val → ℂ := fun i => (B i.1.1.2).indicator fun q =>
    ∑ y ∈ σM (mP i.1) i.2, βM (mP i.1) i.2 y *
      θ (d.fixEmbed hx y * d.diag (Quotient.out q : ↥S.val))
  have hQC : ∀ i, θ'' i ∈ QC (d') (χ.restrictFix hx hW' hV') := by
    intro i
    obtain ⟨hU, hS, hΓ⟩ := hvd (mP i.1).1 (mP i.1).2.1.1 (mP i.1).2.1.2 i.2
    have hT := S.property.1 hS
    exact indicator_mem_QC (d') _ (hA _) (d.descended_mem_QC hx hxss hW' hV' hθ hω' hT
      (hUfix _ hU hT) hΓ fun g' hg' => hcent g' hg' _ hU hT)
  have hintI : ∀ i : ι, Integrable (fun q : d.TorusQuot S.val =>
      (if ((Quotient.out q : ↥S.val) : ↥(GSpin d.QW)) ∈ U ∧
          d.IsGammaElt (Quotient.out q : ↥S.val) ∧
          d.torusOf (Quotient.out q : ↥S.val) = S.val then
        (Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥S.val) : ↥d.G) :
          d.ambientˣ)) : ℂ)
      else 0) * a'' i q) (probHaar (d.TorusQuot S.val)) := by
    rintro ⟨p, j⟩
    have hint : ∀ y ∈ σM (mP p) j, Integrable (fun q : d.TorusQuot S.val =>
        (if ((Quotient.out q : ↥S.val) : ↥(GSpin d.QW)) ∈ U ∧
            d.IsGammaElt (Quotient.out q : ↥S.val) ∧
            d.torusOf (Quotient.out q : ↥S.val) = S.val then
          (Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥S.val) : ↥d.G) :
            d.ambientˣ)) : ℂ)
        else 0) *
          (B p.1.2).indicator
            (fun q' => θ (d.fixEmbed hx y * d.diag (Quotient.out q' : ↥S.val))) q)
        (probHaar (d.TorusQuot S.val)) := fun y hy => by
      obtain ⟨hyω, hyreg⟩ := hσd (mP p).1 (mP p).2.1.1 (mP p).2.1.2 j y hy
      exact d.integrable_weight_mul_descended_eval hx ψ hθ hUoT hUsc hUfix S hyreg
        (hdom y hyω) _ (hB _)
    refine (integrable_finsetSum (σM (mP p) j) fun y hy =>
      (hint y hy).const_mul (βM (mP p) j y)).congr (Filter.Eventually.of_forall fun q => ?_)
    simp only [a'']
    by_cases hq : q ∈ B p.1.2
    · simp only [Set.indicator_of_mem hq]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    · simp only [Set.indicator_of_notMem hq, mul_zero, Finset.sum_const_zero]
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => θ'' (e.symm i), fun i => a'' (e.symm i), fun i => hQC _,
    fun i => hintI _, ?_⟩
  · intro q hqU hqΓ c t' ht'Γ ht'T
    have hss' := isSS_diag_of_isGammaElt (d') ht'Γ
    have hbT := S.property.1 (Quotient.out q).property
    have hfQC := d.descended_mem_QC hx hxss hW' hV' hθ hω' hbT (hUfix _ hqU hbT) hqΓ
      fun g' hg' => hcent g' hg' _ hqU hbT
    refine Eq.trans ?_ (e.symm.sum_comp (fun i => a'' i q *
      germ (d').G (d').lie (d').bilin ψ (θ'' i) ((d').diag t') (orbitChoice (d') t'))).symm
    by_cases hω : (d').diag t' ∈ ω'
    · have htT : t' ∈ (Quot.out c).1 := ht'T ▸ (d').self_mem_torusOf t'
      obtain ⟨m₀, hm₀u, hΩm₀, hVm₀⟩ := hu c ⟨t', htT⟩ q
      let s₀ : M → Bool := fun m => decide ((d').diag t' ∈ ΩM m)
      let τ₀ : M → Bool := fun m => decide (q ∈ VM m)
      let p₀ : P := ⟨(s₀, τ₀), ⟨c, ⟨m₀, hm₀u⟩⟩, decide_eq_true hΩm₀, decide_eq_true hVm₀⟩
      refine germ_eq_sum_of_eqOn ψ (d') Finset.univ (fun i => a'' i q) hss'
        ((hfQC.1 ψ).2 _ hss') (fun i _ => ((hQC i).1 ψ).2 _ hss') ((hA s₀).1.inter hω'.1)
        ⟨(memA _ _).2 rfl, hω⟩ ?_ _
      rintro g' ⟨⟨hg'A, hg'ω⟩, hreg⟩
      have hs₀ : s₀ = fun m => decide (g' ∈ ΩM m) := (memA _ _).1 hg'A
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hg'ω]
      rw [Fintype.sum_sigma, Finset.sum_eq_single p₀]
      · obtain ⟨hmP1, hmP2⟩ := hmP p₀
        have hgm : g' ∈ ΩM (mP p₀) := by
          have h1 : s₀ (mP p₀) = true := hmP1
          rw [hs₀] at h1
          exact of_decide_eq_true h1
        have hqm : q ∈ VM (mP p₀) := of_decide_eq_true hmP2
        rw [hid (mP p₀).1 (mP p₀).2.1.1 (mP p₀).2.1.2 q hqm hqU hqΓ g' hgm hg'ω hreg]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hqB : q ∈ B τ₀ := (memB _ _).2 rfl
        simp only [θ'', a'']
        rw [Set.indicator_of_mem (show q ∈ B (p₀ : (M → Bool) × (M → Bool)).2 from hqB),
          Set.indicator_of_mem (show g' ∈ A (p₀ : (M → Bool) × (M → Bool)).1 from hg'A),
          Set.indicator_of_mem hg'ω]
      · intro p _ hp
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases h1 : p.1.1 = s₀
        · have h2 : p.1.2 ≠ τ₀ := fun h2 => hp (Subtype.ext (Prod.ext h1 h2))
          have hqB : q ∉ B p.1.2 := fun h => h2 ((memB _ _).1 h)
          simp only [a'', Set.indicator_of_notMem hqB, zero_mul]
        · have hgA : g' ∉ A p.1.1 := fun h => h1 (((memA _ _).1 h).trans hs₀.symm)
          simp only [θ'', Set.indicator_of_notMem hgA, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [germ_eq_zero_of_notMem_closed (d') ψ hω'.2.1
        (fun g _ hg => Set.indicator_of_notMem hg _) hss' hω]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      rw [germ_eq_zero_of_notMem_closed (d') ψ hω'.2.1 (fun g _ hg => ?_) hss' hω, mul_zero]
      simp only [θ'']
      by_cases hgA : g ∈ A i.1.1.1
      · rw [Set.indicator_of_mem hgA, Set.indicator_of_notMem hg]
      · rw [Set.indicator_of_notMem hgA]

/-- **The finite-span hypothesis `DescentMGeomSplit` holds** (Thesis Prop 12.1.1(i),
(12.1.6)–(12.1.7); BP Astérisque 418, proof of Prop 11.2.1, (11.2.10)), for every `χ`, whenever
neither `W'_x` nor `V'_x` is a hyperbolic plane: `exists_global_germ_split` and
`mGeomS_eq_sum_of_germ_eq_rep`. -/
theorem descentMGeomSplit (ψ : NontrivialAddChar F)
    (hW' : ¬ IsHypPlane (d').QW) (hV' : ¬ IsHypPlane (d').QV)
    (χ : CentralCharOn d) : d.DescentMGeomSplit ψ hx χ := by
  intro hxss
  obtain ⟨N, hN, N', hN', hdom⟩ := d.exists_nhds_hcent_weylDisc_fixEmbed_mul hx hxss hW' hV'
  refine ⟨N, hN, N', hN', fun ω' U Ω hD θ hθ _ cl => ?_⟩
  obtain ⟨hω', -, -, hUcl, -, hUoT, hUsc, -, -, -, hUfix, -⟩ := id hD
  obtain ⟨n, θ', a, hQC, hint, hgerm⟩ :=
    d.exists_global_germ_split hx ψ hxss hW' hV' hθ hω' hUcl hUoT hUsc
      (fun u hu huT => (hUfix u hu huT).1) (hdom ω' U Ω hD) (Quot.out cl)
  exact ⟨n, fun _ => χ.restrictFix hx hW' hV', θ', a, hQC, hint,
    fun q hqU hqΓ _ s hs =>
      mGeomS_eq_sum_of_germ_eq_rep ψ (d') hQC (fun i => a i q) (hgerm q hqU hqΓ) hs⟩

end Glue

end GGPData

/-- **Step (S1) of Thesis Prop 12.1.1(i)** (descent away from `1`, (12.1.6)–(12.1.8)), with the
finite-span hypothesis of `S1_of_descentMGeomSplit` discharged by `GGPData.descentMGeomSplit`. -/
theorem S1_proved (ψ : NontrivialAddChar F) :
    ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ (x : ↥(GSpin d.QW)) (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)),
      IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW) →
      specP d.QW x ≠ 1 →
      (∀ (χ' : CentralCharOn (d.restrictFix x hx)) (θ' : ↥(d.restrictFix x hx).G → ℂ),
        θ' ∈ QC (d.restrictFix x hx) χ' →
        ∃ L : ℂ, Tendsto (mGeomS ψ (d.restrictFix x hx) θ') (𝓝[>] (0 : ℝ)) (𝓝 L)) →
      ∀ χ : CentralCharOn d, ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ d.diag x ∈ Ω ∧
        ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0) →
          ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) :=
  S1_of_descentMGeomSplit ψ fun d _ _ _ hx _ hW' hV' χ => d.descentMGeomSplit hx ψ hW' hV' χ

/-- **Thesis Prop 12.1.1(i), (12.1.4)**: `lim_{s → 0⁺} m_{geom,s}(θ)` exists for `θ ∈ QC(G(F), χ)`
(`tendsto_mGeomS_of_mem_QC_of_descentMGeomSplit` with `GGPData.descentMGeomSplit`). -/
theorem tendsto_mGeomS_of_mem_QC_of_descent (d : GGPData F) {χ : CentralCharOn d}
    {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ) :
    ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) :=
  tendsto_mGeomS_of_mem_QC_of_descentMGeomSplit ψ
    (fun d _ _ _ hx _ hW' hV' χ => d.descentMGeomSplit hx ψ hW' hV' χ) d hθ

end GSpinGGP
