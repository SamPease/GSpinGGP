/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DescentLocalSpan
import GSpinGGP.TraceFormula.DescentSplit
import GSpinGGP.TraceFormula.MGeomGluing

/-!
# Gluing the local finite decompositions of descended quasi-characters

Thesis Prop 12.1.1(i), proof of (12.1.6)–(12.1.7); Beuzart-Plessis, Astérisque 418, proof of
Prop 11.2.1, (11.2.10).

* `germ_eq_sum_of_eqOn`: if `θ = ∑ a_i θ_i` on the regular points of an open neighbourhood of a
  semisimple `x`, and all of them have local expansions at `x`, then
  `c_{θ,O}(x) = ∑ a_i c_{θ_i,O}(x)` (uniqueness of the local expansion).
* `mGeomS_eq_sum_of_germ_eq_rep`: `m_{geom,s}` is determined by the germs at the points `t` whose
  torus is the chosen representative of its class.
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

namespace GGPData

section Glue

variable {d} {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

local notation "d'" => d.restrictFix x hx

/-- **Local data at one point** `(h', q₀)`, `h'` semisimple: an invariant clopen `Ω'₀ ∋ h'`, an
open `V₀ ∋ q₀` and the finite decomposition of `exists_local_finite_span_fixEmbed_mul` on the
regular points of `Ω'₀ ∩ ω'`, for `out q ∈ U ∩ Γ(G,H)`, `q ∈ V₀`.  When `h' ∉ ω'` or
`out q₀ ∉ U` the decomposition is empty (`Ω'₀ = G'_x ∖ ω'`, resp. `V₀` misses `U`). -/
theorem exists_local_data_fixEmbed_mul (ψ : NontrivialAddChar F) (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) :
      CliffordAlgebra d.QW))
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
      Set.mem_univ _, fun j => j.elim0, fun j => j.elim0, fun q _ _ _ g' hg' hg'ω _ => absurd hg'ω hg'⟩

end Glue

end GGPData

end GSpinGGP
