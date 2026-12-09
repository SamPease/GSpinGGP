/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.MGeomGluing
import GSpinGGP.TraceFormula.DescentMGeom
import GSpinGGP.TraceFormula.DescentCovering
import GSpinGGP.TraceFormula.MGeomDescent

/-!
# The limit `s → 0⁺` through the semisimple descent (step (S1) of Thesis Prop 12.1.1(i))

The semisimple descent identity `mGeomS_descent_of_exists_descentDomain` writes, for `s > 0`,
```
m_{geom,s}(θ) = |C_x|⁻¹ Δ(x)^{s−1/2} ∑_{[S]} |W_{T_x}(S)|⁻¹ ∫_{S/A} w_S(b) m'_{geom,s}(θ'_b) db,
```
`w_S(b) = 1_{U ∩ S_♮}(b) D^G(b)^{1/2}`, `θ'_b = 1_{ω'} θ(fixEmbed(·) · diag b)` on the descended
datum `d' = d.restrictFix x hx`.  The induction hypothesis of (S1) gives `lim_{s → 0⁺} m'_{geom,s}(θ')`
for every quasi-character `θ'` of `d'`; to pass the limit through the integral over `b`, Thesis
Prop 12.1.1(i) (proof of (12.1.6)) and BP Astérisque 418, Prop 11.2.1 (proof of (11.2.10), p. 242)
use that the descended quasi-character lies in `QC(G'_x) ⊗̂ QC(G''_x)` (BP Prop 4.4.1(v), printed in
BP §4.4 for `F = ℝ`) together with BP App. A.5.3 and the uniform boundedness principle.  For
`p`-adic `F` the spaces `QC_c` carry the finest locally convex topology (BP §4.1, p. 74), so this
amounts to: the descended family is, at the level of `m'_{geom,s}`, a finite linear combination of
fixed quasi-characters of `d'`.  That statement is the hypothesis `DescentMGeomSplit` below; it is
not proved here.

* `mGeomS_eq_sum_of_germ_eq_rep`: if the germs of `θ` at the points of `Γ(G,H)` (with the chosen
  representative torus) are a finite linear combination of those of quasi-characters `θ_i`, then so
  is `m_{geom,s}(θ)`, `s > 0`.
* `IsDescentDomain`: the clauses of `exists_descentDomain`, as one predicate
  (`exists_isDescentDomain`).
* `DescentMGeomSplit`: for all sufficiently small descent domains, the functions `θ'_b`,
  `b ∈ U ∩ S_♮`, have `m'_{geom,s}(θ'_b) = ∑_i a_i(b) m'_{geom,s}(θ'_i)` for finitely many
  `θ'_i ∈ QC(d')` and coefficients with `w_S a_i` integrable on `S/A`.
* `exists_isInvariantClopen_tendsto_mGeomS_of_descentMGeomSplit`, `S1_of_descentMGeomSplit`: step
  (S1) of `tendsto_mGeomS_of_mem_QC_of_S1_S2` from `DescentMGeomSplit`.  When `W'_x` or `V'_x` is a
  hyperbolic plane no hypothesis is needed: `m'_{geom,s}` is then constant in `s`
  (`mGeomS_eq_of_forall_torusOf_eq_one`).
-/

noncomputable section

open MeasureTheory Topology Filter

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 0. Existence of limits under algebraic operations -/

section ExistsTendsto

variable {α : Type*} {l : Filter α}

theorem exists_tendsto_of_eventuallyEq {f g : α → ℂ} (h : ∀ᶠ s in l, f s = g s)
    (hg : ∃ L, Tendsto g l (𝓝 L)) : ∃ L, Tendsto f l (𝓝 L) :=
  let ⟨L, hL⟩ := hg; ⟨L, hL.congr' (h.mono fun _ hs => hs.symm)⟩

theorem exists_tendsto_mul {f g : α → ℂ} (hf : ∃ L, Tendsto f l (𝓝 L))
    (hg : ∃ L, Tendsto g l (𝓝 L)) : ∃ L, Tendsto (fun s => f s * g s) l (𝓝 L) :=
  let ⟨_, hL⟩ := hf; let ⟨_, hM⟩ := hg; ⟨_, hL.mul hM⟩

theorem exists_tendsto_const (c : ℂ) : ∃ L, Tendsto (fun _ : α => c) l (𝓝 L) :=
  ⟨c, tendsto_const_nhds⟩

theorem exists_tendsto_finsetSum {ι : Type*} (u : Finset ι) {f : ι → α → ℂ}
    (h : ∀ i ∈ u, ∃ L, Tendsto (f i) l (𝓝 L)) :
    ∃ L, Tendsto (fun s => ∑ i ∈ u, f i s) l (𝓝 L) := by
  have h' : ∀ i, ∃ L, i ∈ u → Tendsto (f i) l (𝓝 L) := fun i => by
    by_cases hi : i ∈ u
    · obtain ⟨L, hL⟩ := h i hi
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose L hL using h'
  exact ⟨_, tendsto_finsetSum u fun i hi => hL i hi⟩

theorem exists_tendsto_tsum_of_finite {ι : Type*} [Finite ι] {f : ι → α → ℂ}
    (h : ∀ i, ∃ L, Tendsto (f i) l (𝓝 L)) :
    ∃ L, Tendsto (fun s => ∑' i, f i s) l (𝓝 L) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  simp only [tsum_fintype]
  exact exists_tendsto_finsetSum Finset.univ fun i _ => h i

theorem exists_tendsto_of_forall_eq {f : α → ℂ} (a : α) (h : ∀ s, f s = f a) :
    ∃ L, Tendsto f l (𝓝 L) :=
  ⟨f a, by rw [show f = fun _ => f a from funext h]; exact tendsto_const_nhds⟩

end ExistsTendsto

namespace GGPData

variable (ψ : NontrivialAddChar F) (d : GGPData F)

/-! ## 1. Linear combinations of germs -/

/-- **`m_{geom,s}` of a germ-wise linear combination**: if at every `t ∈ Γ(G,H)` whose torus is
the chosen representative of its class the germ `c_{θ,O_t}(t)` is `∑_i a_i c_{θ_i,O_t}(t)` for
quasi-characters `θ_i ∈ QC(G, χ_i)`, then `m_{geom,s}(θ) = ∑_i a_i m_{geom,s}(θ_i)` for `s > 0`
(only these points enter `m_{geom,s}`; the integrands agree pointwise and each `θ_i` has
integrable integrands, `isTorusIntegrable_of_mem_QC`).  `θ` itself need not be a
quasi-character. -/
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

/-! ## 2. Descent domains and the finite-span hypothesis -/

variable {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- `(ω', U, Ω)` is a **descent domain at `x` inside `(N, N')`**: the conjunction of the clauses of
`exists_descentDomain` (Thesis Prop 12.1.1(i), (6.5.2), Lemma 6.5.4; BP Astérisque 418, (11.1.2),
Lemma 11.1.1 and (11.2.11)–(11.2.12)), in the same order. -/
def IsDescentDomain (N : Set ↥(GSpin d.QW)) (N' : Set ↥(d.restrictFix x hx).G)
    (ω' : Set ↥(d.restrictFix x hx).G) (U : Set ↥(GSpin d.QW)) (Ω : Set ↥d.G) : Prop :=
  IsInvariantClopen (d.restrictFix x hx) ω' ∧ (1 : ↥(d.restrictFix x hx).G) ∈ ω' ∧
    x ∈ U ∧ IsClosed U ∧ IsOpen (Subtype.val ⁻¹' U : Set ↥(Subgroup.centralizer {x})) ∧
    IsOpen (Subtype.val ⁻¹' U : Set ↥(d.torusOf x)) ∧
    (∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U) ∧
    (∀ g : ↥(GSpin d.QW), (g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin d.QW (-1)) →
      ∀ u ∈ U, g * u * g⁻¹ ∈ U) ∧
    IsInvariantClopen d Ω ∧ d.diag x ∈ Ω ∧
    (∀ u ∈ U, u ∈ d.torusOf x → fixedSub u = fixedSub x ∧ deltaGGP d u = deltaGGP d x) ∧
    -- covering
    (∀ t : ↥(GSpin d.QW), d.diag t ∈ Ω →
      ∃ (g : ↥(GSpin d.QW)) (c : Fˣ) (y' : ↥(GSpin (d.restrictFix x hx).QW))
        (u : ↥(GSpin d.QW)), u ∈ U ∧ u ∈ d.torusOf x ∧ (d.restrictFix x hx).diag y' ∈ ω' ∧
        g * t * g⁻¹ = GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u *
          scalarGSpin d.QW c) ∧
    -- rigidity
    (∀ (y'₁ y'₂ : ↥(GSpin (d.restrictFix x hx).QW)) (u₁ u₂ : ↥(GSpin d.QW)),
      u₁ ∈ U → u₁ ∈ d.torusOf x → (d.restrictFix x hx).diag y'₁ ∈ ω' →
      u₂ ∈ U → u₂ ∈ d.torusOf x → (d.restrictFix x hx).diag y'₂ ∈ ω' →
      ∀ (g : ↥(GSpin d.QW)) (c : Fˣ),
        g * (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₁ * u₁) * g⁻¹ =
          GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₂ * u₂ * scalarGSpin d.QW c →
        g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin d.QW (-1)) ∧
    -- twist stability of ω'
    (∀ g : ↥(GSpin d.QW), (g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin d.QW (-1)) →
      ∀ y'₁ y'₂ : ↥(GSpin (d.restrictFix x hx).QW),
        g * GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₁ * g⁻¹ =
          GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₂ →
        (d.restrictFix x hx).diag y'₁ ∈ ω' → (d.restrictFix x hx).diag y'₂ ∈ ω') ∧
    -- transport
    (∀ (y' : ↥(GSpin (d.restrictFix x hx).QW)) (u : ↥(GSpin d.QW)), u ∈ U → u ∈ d.torusOf x →
      (d.restrictFix x hx).diag y' ∈ ω' →
      (∀ g : ↥d.G,
        g * d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) =
          d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) * g →
        g * d.diag x = d.diag x * g) ∧
      weylDisc d.lie ((d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) :
          ↥d.G) : d.ambientˣ) =
        weylDisc (d.restrictFix x hx).lie (((d.restrictFix x hx).diag y' :
            ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) *
          weylDisc d.lie ((d.diag u : ↥d.G) : d.ambientˣ)) ∧
    -- smallness
    (∀ u ∈ U, u * x = x * u) ∧
    (∀ u ∈ U, ∃ (h k : ↥(GSpin d.QW)) (c : Fˣ), h * x = x * h ∧ k ∈ N ∧ k * x = x * k ∧
      (u ∈ d.torusOf x → k ∈ d.torusOf x) ∧ u = h * k * h⁻¹ * scalarGSpin d.QW c) ∧
    (∀ z ∈ ω', ∃ (a : ↥(d.restrictFix x hx).AG) (b : ↥(d.restrictFix x hx).G),
      (a : ↥(d.restrictFix x hx).G)⁻¹ * (b * z * b⁻¹) ∈ N')

/-- Descent domains exist inside any neighbourhoods `N ∋ x`, `N' ∋ 1` (`exists_descentDomain`). -/
theorem exists_isDescentDomain
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (hW : ¬ IsHypPlane d.QW)
    {N : Set ↥(GSpin d.QW)} (hN : N ∈ 𝓝 x) {N' : Set ↥(d.restrictFix x hx).G}
    (hN' : N' ∈ 𝓝 (1 : ↥(d.restrictFix x hx).G)) :
    ∃ (ω' : Set ↥(d.restrictFix x hx).G) (U : Set ↥(GSpin d.QW)) (Ω : Set ↥d.G),
      d.IsDescentDomain hx N N' ω' U Ω :=
  d.exists_descentDomain hx hss hW hN hN'

open Classical in
/-- **The finite-span hypothesis for the descent at `x`** (the `p`-adic form of what Thesis
Prop 12.1.1(i), proof of (12.1.6), and BP Astérisque 418, proof of Prop 11.2.1, (11.2.10) p. 242,
take from BP Prop 4.4.1(v) and App. A.5.3; not proved here).  For `x` semisimple there are
neighbourhoods `N ∋ x`, `N' ∋ 1` such that for every descent domain `(ω', U, Ω)` inside `(N, N')`,
every `θ ∈ QC(G, χ⁻¹)` vanishing on regular elements off `Ω` and every class `[S]` of `Γ`-tori of
`T_x` meeting `U`, there are finitely many `θ'_i ∈ QC(G'_x, χ'_i)` and functions `a_i` on `S/A` with
`b ↦ w_S(b) a_i(b)` integrable (`w_S(b) = 1_{U ∩ S_♮}(b) D^G(b)^{1/2}`) and
`m'_{geom,s}(θ'_b) = ∑_i a_i(b) m'_{geom,s}(θ'_i)` for `b ∈ U ∩ S_♮` and `s > 0`, where
`θ'_b = 1_{ω'} θ(fixEmbed(·) · diag b)`.  By `mGeomS_eq_sum_of_germ_eq_rep` it suffices that the
germs of `θ'_b` at the points of `Γ(G'_x, H'_x)` be the same combination of those of the `θ'_i`. -/
def DescentMGeomSplit (χ : CentralCharOn d) : Prop :=
  IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW) →
  ∃ N ∈ 𝓝 x, ∃ N' ∈ 𝓝 (1 : ↥(d.restrictFix x hx).G),
  ∀ (ω' : Set ↥(d.restrictFix x hx).G) (U : Set ↥(GSpin d.QW)) (Ω : Set ↥d.G),
    d.IsDescentDomain hx N N' ω' U Ω →
    ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0) →
    ∀ cl : d.TxGammaClass x U,
      letI : MeasurableSpace (d.TorusQuot (Quot.out cl).val) := borel _
      haveI : BorelSpace (d.TorusQuot (Quot.out cl).val) := ⟨rfl⟩
      ∃ (n : ℕ) (χ' : Fin n → CentralCharOn (d.restrictFix x hx))
        (θ' : Fin n → ↥(d.restrictFix x hx).G → ℂ)
        (a : Fin n → d.TorusQuot (Quot.out cl).val → ℂ),
        (∀ i, θ' i ∈ QC (d.restrictFix x hx) (χ' i)) ∧
        (∀ i, Integrable (fun q : d.TorusQuot (Quot.out cl).val =>
          (if ((Quotient.out q : ↥(Quot.out cl).val) : ↥(GSpin d.QW)) ∈ U ∧
              d.IsGammaElt (Quotient.out q : ↥(Quot.out cl).val) ∧
              d.torusOf (Quotient.out q : ↥(Quot.out cl).val) = (Quot.out cl).val then
            (Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥(Quot.out cl).val) : ↥d.G) :
              d.ambientˣ)) : ℂ)
          else 0) * a i q) (probHaar (d.TorusQuot (Quot.out cl).val))) ∧
        ∀ q : d.TorusQuot (Quot.out cl).val,
          ((Quotient.out q : ↥(Quot.out cl).val) : ↥(GSpin d.QW)) ∈ U →
          d.IsGammaElt (Quotient.out q : ↥(Quot.out cl).val) →
          d.torusOf (Quotient.out q : ↥(Quot.out cl).val) = (Quot.out cl).val →
          ∀ s : ℝ, 0 < s →
            mGeomS ψ (d.restrictFix x hx) (ω'.indicator fun g' =>
                θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥(Quot.out cl).val))) s =
              ∑ i, a i q * mGeomS ψ (d.restrictFix x hx) (θ' i) s

/-! ## 3. Step (S1) from the finite-span hypothesis -/

/-- `s ↦ Δ^{s − 1/2}` has a limit at `0⁺`, for every `Δ ≥ 0` (the exponent `−1/2` is nonzero). -/
theorem exists_tendsto_rpow_sub_half (δ : ℝ) :
    ∃ L : ℂ, Tendsto (fun s : ℝ => ((δ ^ (s - 1 / 2) : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  have h1 : Tendsto (fun s : ℝ => s - 1 / 2) (𝓝 0) (𝓝 ((0 : ℝ) - 1 / 2)) :=
    tendsto_id.sub_const _
  have h2 : Tendsto (fun s : ℝ => δ ^ (s - 1 / 2)) (𝓝 0) (𝓝 (δ ^ ((0 : ℝ) - 1 / 2))) :=
    (Real.continuousAt_const_rpow' (a := δ) (by norm_num)).tendsto.comp h1
  exact ⟨_, ((Complex.continuous_ofReal.tendsto _).comp h2).mono_left nhdsWithin_le_nhds⟩

/-- **Step (S1) at one `x`** (Thesis Prop 12.1.1(i), (12.1.6)–(12.1.7); BP Astérisque 418,
Prop 11.2.1, proof of (11.2.10)–(11.2.12), pp. 242–243), from the induction hypothesis on
`d' = d.restrictFix x hx` and the finite-span hypothesis `DescentMGeomSplit` (needed only when
neither `W'_x` nor `V'_x` is a hyperbolic plane): the invariant clopen `Ω ∋ diag x` of a descent
domain is good, i.e. `lim_{s → 0⁺} m_{geom,s}(θ)` exists for every `θ ∈ QC(G, χ⁻¹)` vanishing on
regular elements off `Ω`.  Proof: the descent identity
`mGeomS_descent_of_exists_descentDomain`; `Δ(x)^{s−1/2}` converges; in the hyperbolic-plane case
`m'_{geom,s}` is constant in `s` (`mGeomS_eq_of_forall_torusOf_eq_one`); otherwise the integral over
`S/A` is `∑_i (∫ w_S a_i) m'_{geom,s}(θ'_i)` and the induction hypothesis applies to each `θ'_i`. -/
theorem exists_isInvariantClopen_tendsto_mGeomS_of_descentMGeomSplit (hW : ¬ IsHypPlane d.QW)
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (hIH : ∀ (χ' : CentralCharOn (d.restrictFix x hx)) (θ' : ↥(d.restrictFix x hx).G → ℂ),
      θ' ∈ QC (d.restrictFix x hx) χ' →
      ∃ L : ℂ, Tendsto (mGeomS ψ (d.restrictFix x hx) θ') (𝓝[>] (0 : ℝ)) (𝓝 L))
    (χ : CentralCharOn d)
    (hsplit : ¬ IsHypPlane (d.restrictFix x hx).QW → ¬ IsHypPlane (d.restrictFix x hx).QV →
      d.DescentMGeomSplit ψ hx χ) :
    ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ d.diag x ∈ Ω ∧
      ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0) →
        ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  classical
  -- the neighbourhoods `N, N'` (from the hypothesis when there is no hyperbolic plane)
  by_cases hHP : IsHypPlane (d.restrictFix x hx).QW ∨ IsHypPlane (d.restrictFix x hx).QV
  · -- `m'_{geom,s}` is constant in `s`
    have hT : ∀ y : ↥(GSpin (d.restrictFix x hx).QW), (d.restrictFix x hx).IsGammaElt y →
        (d.restrictFix x hx).torusOf y = (d.restrictFix x hx).torusOf 1 := by
      rcases hHP with hW' | hV'
      · exact fun _ hy => (d.restrictFix x hx).torusOf_eq_torusOf_one_of_isGammaElt hW' hy
      · exact fun y _ => torusOf_eq_one_of_central y (HypVAux.gspinW_mem_range hV' y)
    obtain ⟨ω', U, Ω, hD⟩ := d.exists_isDescentDomain hx hxss hW Filter.univ_mem Filter.univ_mem
    obtain ⟨hω', h1ω', -, -, -, hUoT, hUsc, hUpm, hΩ, hxΩ, hUfix, hcov, hrig, htw, htr, -⟩ := hD
    have := d.finite_txGammaClass hx hxss (U := U) fun u hu huT => (hUfix u hu huT).1
    refine ⟨Ω, hΩ, hxΩ, fun θ hθ hθ0 => ?_⟩
    refine exists_tendsto_of_eventuallyEq (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) =>
      d.mGeomS_descent_of_exists_descentDomain hx ψ hxss hθ hω' h1ω' hUoT hUsc hUpm hΩ.2.1 hθ0
        hUfix hcov hrig htw htr hs) ?_
    refine exists_tendsto_mul (exists_tendsto_mul (exists_tendsto_const _)
      (exists_tendsto_rpow_sub_half _)) (exists_tendsto_tsum_of_finite fun cl => ?_)
    refine exists_tendsto_mul (exists_tendsto_const _) (exists_tendsto_of_forall_eq 1 fun s => ?_)
    refine congrArg _ (funext fun q => ?_)
    rw [mGeomS_eq_of_forall_torusOf_eq_one ψ _ hT _ s 1]
  · push Not at hHP
    obtain ⟨N, hN, N', hN', H⟩ := hsplit hHP.1 hHP.2 hxss
    obtain ⟨ω', U, Ω, hD⟩ := d.exists_isDescentDomain hx hxss hW hN hN'
    have hD' := hD
    obtain ⟨hω', h1ω', -, -, -, hUoT, hUsc, hUpm, hΩ, hxΩ, hUfix, hcov, hrig, htw, htr, -⟩ := hD'
    have := d.finite_txGammaClass hx hxss (U := U) fun u hu huT => (hUfix u hu huT).1
    refine ⟨Ω, hΩ, hxΩ, fun θ hθ hθ0 => ?_⟩
    refine exists_tendsto_of_eventuallyEq (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) =>
      d.mGeomS_descent_of_exists_descentDomain hx ψ hxss hθ hω' h1ω' hUoT hUsc hUpm hΩ.2.1 hθ0
        hUfix hcov hrig htw htr hs) ?_
    refine exists_tendsto_mul (exists_tendsto_mul (exists_tendsto_const _)
      (exists_tendsto_rpow_sub_half _)) (exists_tendsto_tsum_of_finite fun cl => ?_)
    refine exists_tendsto_mul (exists_tendsto_const _) ?_
    let S := (Quot.out cl).val
    let _ : MeasurableSpace (d.TorusQuot S) := borel _
    have _ : BorelSpace (d.TorusQuot S) := ⟨rfl⟩
    obtain ⟨n, χ', θ', a, hQC, hint, hid⟩ := H ω' U Ω hD θ hθ hθ0 cl
    set w : d.TorusQuot S → ℂ := fun q =>
      if ((Quotient.out q : ↥S) : ↥(GSpin d.QW)) ∈ U ∧ d.IsGammaElt (Quotient.out q : ↥S) ∧
          d.torusOf (Quotient.out q : ↥S) = S then
        (Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥S) : ↥d.G) : d.ambientˣ)) : ℂ)
      else 0 with hw
    refine exists_tendsto_of_eventuallyEq (g := fun s => ∑ i, (∫ q, w q * a i q
      ∂(probHaar (d.TorusQuot S))) * mGeomS ψ (d.restrictFix x hx) (θ' i) s)
      (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) => ?_)
      (exists_tendsto_finsetSum _ fun i _ =>
        exists_tendsto_mul (exists_tendsto_const _) (hIH _ _ (hQC i)))
    have hpt : ∀ q : d.TorusQuot S, w q * mGeomS ψ (d.restrictFix x hx) (ω'.indicator fun g' =>
        θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥S))) s =
        ∑ i, w q * a i q * mGeomS ψ (d.restrictFix x hx) (θ' i) s := by
      intro q
      by_cases hq : ((Quotient.out q : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
          d.IsGammaElt (Quotient.out q : ↥S) ∧ d.torusOf (Quotient.out q : ↥S) = S
      · rw [hid q hq.1 hq.2.1 hq.2.2 s hs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      · simp [hw, hq]
    show ∫ q, w q * _ ∂(probHaar (d.TorusQuot S)) = _
    simp only [hpt]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _
    · exact fun i _ => (hint i).mul_const _

end GGPData

/-- **Step (S1) of `tendsto_mGeomS_of_mem_QC_of_S1_S2`** (Thesis Prop 12.1.1(i), (12.1.6)–(12.1.7);
BP Astérisque 418, Prop 11.2.1, pp. 242–243), with exactly the type of the hypothesis `S1` there,
from the finite-span hypothesis `DescentMGeomSplit` for every datum and every `x` without a
hyperbolic plane in `(W'_x, V'_x)`. -/
theorem S1_of_descentMGeomSplit (ψ : NontrivialAddChar F)
    (hsplit : ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ (x : ↥(GSpin d.QW)) (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)),
      specP d.QW x ≠ 1 →
      ¬ IsHypPlane (d.restrictFix x hx).QW → ¬ IsHypPlane (d.restrictFix x hx).QV →
      ∀ χ : CentralCharOn d, d.DescentMGeomSplit ψ hx χ) :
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
  fun d hW hV x hx hxss hx1 hIH χ =>
    d.exists_isInvariantClopen_tendsto_mGeomS_of_descentMGeomSplit ψ hx hW hxss hIH χ
      fun hW' hV' => hsplit d hW hV x hx hx1 hW' hV' χ

/-- **Thesis Prop 12.1.1(i), (12.1.4)**, from the finite-span hypothesis `DescentMGeomSplit` and
step (S2) of `tendsto_mGeomS_of_mem_QC_of_S1_S2` (step (S1) is `S1_of_descentMGeomSplit`). -/
theorem tendsto_mGeomS_of_mem_QC_of_descentMGeomSplit_S2 (ψ : NontrivialAddChar F)
    (hsplit : ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ (x : ↥(GSpin d.QW)) (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)),
      specP d.QW x ≠ 1 →
      ¬ IsHypPlane (d.restrictFix x hx).QW → ¬ IsHypPlane (d.restrictFix x hx).QV →
      ∀ χ : CentralCharOn d, d.DescentMGeomSplit ψ hx χ)
    (S2 : ∀ (d : GGPData F), ¬ IsHypPlane d.QW → ¬ IsHypPlane d.QV →
      ∀ χ : CentralCharOn d,
      (∀ θ ∈ QC d χ, VanishesNearOne d θ →
        ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L)) →
      ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ (1 : ↥d.G) ∈ Ω ∧
        ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0) →
          ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L))
    (d : GGPData F) {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ) :
    ∃ L : ℂ, Tendsto (mGeomS ψ d θ) (𝓝[>] (0 : ℝ)) (𝓝 L) :=
  tendsto_mGeomS_of_mem_QC_of_S1_S2 ψ (S1_of_descentMGeomSplit ψ hsplit) S2 d hθ

end GSpinGGP
