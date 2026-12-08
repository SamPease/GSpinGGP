/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GoodNhdNonEll
import GSpinGGP.TraceFormula.Geometric
import GSpinGGP.TraceFormula.MGeomGluing
import GSpinGGP.GGP.Contraction

/-!
# Good neighbourhoods away from `H(F)`

The local form of Thesis Prop 12.3.1 (BP Astérisque 418, Prop 11.6.1) at a point `c ∈ G(F)` that
is not near-central, reduced to the case of an elliptic semisimple part `diag x`, `x ∈ GSpin(W)`.

* §1 **Neighbourhoods missing `H(F)` are good.**  On an invariant clopen `Ω` disjoint from `H(F)`,
  both sides of the geometric expansion vanish (`isGeomGood_of_disjoint_H`).
* §2 **Contraction onto the diagonal** (Thesis §5.1.2).  An invariant clopen set meeting `H(F)` at
  `h = (a, a n)` contains `diag a` (`diag_fst_mem_of_mem_H`): a cocharacter of the flag of `Z`
  contracts `n` while fixing `a` up to central scalars (`exists_tendsto_conj_flagStab`).
* §3 **The closedness statement BP (11.1.2).**  A semisimple `s ∉ A_G(F)` that is not
  `A_G(F)`-conjugate to some `diag x` has an invariant clopen neighbourhood disjoint from `H(F)`
  (`exists_isInvariantClopen_disjoint_H_or`, for `W`, `V` not hyperbolic planes; the case of a
  hyperbolic plane `W` is `exists_isInvariantClopen_disjoint_H_of_isHypPlane_QW`).
* §4 **Reduction** of `exists_good_nhd_of_not_nearCentral` to the elliptic diagonal case
  `exists_good_nhd_of_diag_ell` (`exists_good_nhd_of_not_nearCentral_of_diag_ell`).
-/

noncomputable section

open Topology Filter

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (ψ : NontrivialAddChar F) (d : GGPData F)

/-! ## 1. Neighbourhoods disjoint from `H(F)` -/

section DisjointH

variable (χ : CentralCharOn d)

/-- **An invariant clopen set disjoint from `H(F)` is good** (first case of Thesis Prop 12.3.1):
for `f` supported in `Ω`, `f` vanishes on every conjugate of `H(F)`, so `J(f) = 0`
(`distribJ_eq_zero_of_conj_notMem`); and `θ_f` vanishes on the regular points of the open set
`Ωᶜ ⊇ H(F)` (`thetaF_eq_zero_of_support_subset`), so every germ at a point `diag t` of
`Γ(G,H)` vanishes and `m_geom(θ_f) = 0`. -/
theorem isGeomGood_of_disjoint_H {Ω : Set ↥d.G} (hΩ : IsInvariantClopen d Ω)
    (hH : ∀ h ∈ d.H, h ∉ Ω) : IsGeomGood ψ d χ Ω := by
  intro f hf hsupp
  have hJ : distribJ d ψ f = 0 := by
    refine distribJ_eq_zero_of_conj_notMem ψ d fun x h => ?_
    by_contra hne
    have hmem : x⁻¹ * (h : ↥d.G) * x ∈ Ω := hsupp hne
    have := hΩ.2.2.1 x _ hmem
    have e : x * (x⁻¹ * (h : ↥d.G) * x) * x⁻¹ = h := by group
    rw [e] at this
    exact hH h h.property this
  have hS : ∀ s, mGeomS ψ d (thetaF d f) s = 0 := by
    intro s
    refine mGeomS_eq_zero_of_germ_eq_zero (ψ := ψ) (d := d) (fun c t ht _ => ?_) s
    refine germ_eq_zero_of_eqOn_zero_of_mem (ψ := ψ) (d := d) hΩ.2.1.isOpen_compl (fun g hg => ?_)
      (hH _ (d.diag_mem_H t)) (isSS_diag_of_isGammaElt d ht) _
    exact thetaF_eq_zero_of_support_subset (d := d) (χ := χ) hf hΩ hsupp g hg.2 hg.1
  have hm : mGeom ψ d (thetaF d f) = 0 := by
    have e : mGeomS ψ d (thetaF d f) = fun _ => 0 := funext hS
    unfold mGeom
    rw [e]
    exact tendsto_const_nhds.limUnder_eq
  rw [hJ, hm]

end DisjointH

/-! ## 2. Contraction onto the diagonal -/

section Contraction

/-- **An invariant clopen set meeting `H(F)` at `h = (a, a n)` contains `diag a`** (Thesis §5.1.2,
Borel–Tits contraction).  With `T` the cocharacter lift of `exists_tendsto_conj_flagStab` for the
flag of `Z` and `p = a ∈ P`, both `(a, c_k⁻¹ T^k (a n) T^{-k})` (conjugates of `h` times central
scalars, in `Ω`) and `(a, c_k⁻¹ T^k a T^{-k})` (the same for `diag a`) tend to one limit `ℓ`.
As `Ω` is closed, `ℓ ∈ Ω`; as `Ω` is open, a term of the second sequence lies in `Ω`, and so does
`diag a`. -/
theorem diag_fst_mem_of_mem_H {Ω : Set ↥d.G} (hΩ : IsInvariantClopen d Ω) {h : ↥d.G}
    (hH : h ∈ d.H) (hhΩ : h ∈ Ω) : d.diag (d.fst h) ∈ Ω := by
  obtain ⟨T, hT⟩ := exists_tendsto_conj_flagStab d.nondeg_QV d.flag
  obtain ⟨c, L, hL⟩ := hT _ (d.incl_mem_flagStab (d.fst h))
  set a := d.fst h
  -- the sequences, for `u ∈ N`
  set g : GSpin d.QV → ℕ → ↥d.G := fun u k =>
    d.pair (a, scalarGSpin d.QV (c ^ k)⁻¹ * (T ^ k * (d.incl a * u) * (T ^ k)⁻¹)) with hg
  have hlim : ∀ u ∈ flagUnip d.flag, Tendsto (g u) atTop (𝓝 (d.pair (a, L))) := fun u hu =>
    (d.continuous_pair.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (hL u hu))
  -- `g u k` is a central scalar times a conjugate of `(a, a u)`
  have hscal : ∀ k : ℕ, d.pair (1, scalarGSpin d.QV (c ^ k)⁻¹) ∈ d.AG := fun k =>
    ⟨(1, scalarGSpin d.QV (c ^ k)⁻¹), ⟨(splitCentralGSpin d.QW).one_mem,
      scalarGSpin_mem_splitCentralGSpin _ _⟩, rfl⟩
  have hgk : ∀ u k, g u k = d.pair (1, scalarGSpin d.QV (c ^ k)⁻¹) *
      (d.pair (1, T ^ k) * d.pair (a, d.incl a * u) * (d.pair (1, T ^ k))⁻¹) := fun u k => by
    simp only [hg, ← map_inv, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk, inv_one, one_mul, mul_one]
  have hmem : ∀ {u k}, d.pair (a, d.incl a * u) ∈ Ω → g u k ∈ Ω := fun hu => by
    rw [hgk]
    exact hΩ.2.2.2 ⟨_, hscal _⟩ _ (hΩ.2.2.1 _ _ hu)
  have hmem' : ∀ {u k}, g u k ∈ Ω → d.pair (a, d.incl a * u) ∈ Ω := fun {u k} hu => by
    rw [hgk] at hu
    have h1 := hΩ.2.2.2 ⟨_, hscal k⟩⁻¹ _ hu
    have h2 := hΩ.2.2.1 (d.pair (1, T ^ k))⁻¹ _ (by
      simpa only [InvMemClass.coe_inv, inv_mul_cancel_left] using h1)
    simpa only [inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using h2
  have hhpair : d.pair (a, d.incl a * d.nPart h) = h := by
    rw [show d.incl a * d.nPart h = d.snd h by simp [GGPData.nPart, a]]
    exact d.pair_fst_snd h
  -- the limit lies in `Ω`
  have hLΩ : d.pair (a, L) ∈ Ω :=
    hΩ.2.1.mem_of_tendsto (hlim _ hH) (Eventually.of_forall fun k => hmem (by rwa [hhpair]))
  obtain ⟨k, hk⟩ := ((hlim 1 (flagUnip d.flag).one_mem).eventually
    (hΩ.1.mem_nhds hLΩ)).exists
  have := hmem' hk
  simpa [GGPData.diag] using this

end Contraction

/-! ## 3. The closedness statement BP (11.1.2) -/

section Closedness

/-- Membership in an invariant clopen set is unchanged by `A_G(F)`-translation and conjugation. -/
theorem IsInvariantClopen.mul_conj_mem_iff {Ω : Set ↥d.G} (hΩ : IsInvariantClopen d Ω)
    {a : ↥d.G} (ha : a ∈ d.AG) (k g : ↥d.G) : a * (k * g * k⁻¹) ∈ Ω ↔ g ∈ Ω := by
  refine ⟨fun h => ?_, fun h => hΩ.2.2.2 ⟨a, ha⟩ _ (hΩ.2.2.1 k g h)⟩
  have h1 := hΩ.2.2.2 ⟨a, ha⟩⁻¹ _ h
  have h2 := hΩ.2.2.1 k⁻¹ _ (by simpa only [InvMemClass.coe_inv, inv_mul_cancel_left] using h1)
  simpa only [inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using h2

/-- `diag c = (c, c)` lies in `A_G(F)` for a scalar `c`. -/
theorem diag_scalarGSpin_mem_AG (c : Fˣ) : d.diag (scalarGSpin d.QW c) ∈ d.AG :=
  ⟨(scalarGSpin d.QW c, scalarGSpin d.QV c), ⟨scalarGSpin_mem_splitCentralGSpin _ c,
    scalarGSpin_mem_splitCentralGSpin _ c⟩, d.G_ext rfl (d.incl_scalarGSpin c).symm⟩

/-- `P(π(a k g k⁻¹)) = P(π k) P(π g) P(π k)⁻¹` for `a ∈ A_G(F)` when `P ∘ π` kills `A_G(F)`. -/
theorem coe_specP_mul_conj {U : Type*} [AddCommGroup U] [Module F U] {Q : QuadraticForm F U}
    (π : ↥d.G →* GSpin Q) (hAG : ∀ a ∈ d.AG, specP Q (π a) = 1) {a : ↥d.G} (ha : a ∈ d.AG)
    (k g : ↥d.G) :
    ((specP Q (π (a * (k * g * k⁻¹))) : U ≃ₗ[F] U) : Module.End F U) =
      ((specPUnit Q (π k) : (Module.End F U)ˣ) : Module.End F U) *
        (specP Q (π g) : Module.End F U) *
        (((specPUnit Q (π k))⁻¹ : (Module.End F U)ˣ) : Module.End F U) := by
  rw [map_mul π, map_mul (specP Q), hAG a ha, one_mul, map_mul π, map_mul π, map_inv π,
    coe_specP_mul, coe_specP_mul]
  rfl

/-- A polynomial vanishing at a conjugate `u X u⁻¹` vanishes at `X`. -/
theorem aeval_eq_zero_of_aeval_conj {A : Type*} [Ring A] [Algebra F A] (u : Aˣ) {X : A}
    {q : Polynomial F} (h : Polynomial.aeval ((u : A) * X * ((u⁻¹ : Aˣ) : A)) q = 0) :
    Polynomial.aeval X q = 0 := by
  have e := Polynomial.aeval_algHom_apply (conjAd F u).toAlgHom X q
  have e' : (conjAd F u).toAlgHom X = (u : A) * X * ((u⁻¹ : Aˣ) : A) := rfl
  rw [e', h] at e
  exact (conjAd F u).injective (by rw [map_zero]; exact e.symm)

/-- **The Taylor step on one factor.**  Let `π : G(F) → GSpin(U)` be continuous with `P ∘ π`
trivial on `A_G(F)`, `s ∈ G(F)` with `P(π s)` semisimple, and `y = a k (s z) k⁻¹` with `y`
semisimple on this factor.  If such representations exist with `z` (commuting with `s`)
arbitrarily close to `1`, then `P(π z) = 1` as soon as `z` is close enough to `1`: the minimal
polynomial `q` of `P(π y)` is squarefree and kills `P(π s) P(π z)`, and the simple-root Taylor
argument (`eventually_eq_one_of_frequently`) applies at `P(π z) = 1`. -/
theorem eventually_specP_eq_one_of_conj {U : Type*} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] [TopologicalSpace U] [IsModuleTopology F U] {Q : QuadraticForm F U}
    (π : ↥d.G →* GSpin Q) (hπ : Continuous π) (hAG : ∀ a ∈ d.AG, specP Q (π a) = 1)
    {s y : ↥d.G}
    (hy : Module.End.IsSemisimple (specP Q (π y) : Module.End F U))
    (R : ↥d.G → Prop)
    (hR : ∀ z, R z → z * s = s * z ∧ ∃ a ∈ d.AG, ∃ k : ↥d.G, y = a * (k * (s * z) * k⁻¹))
    (hfreq : ∀ O ∈ 𝓝 (1 : ↥d.G), ∃ z ∈ O, R z) :
    ∀ᶠ z in 𝓝 (1 : ↥d.G), R z → specP Q (π z) = 1 := by
  have : IsModuleTopology F (Module.End F U) := ⟨rfl⟩
  have : ContinuousSMul F (Module.End F U) := IsModuleTopology.toContinuousSMul F _
  set M : Module.End F U := (specP Q (π s) : Module.End F U)
  set q := minpoly F (specP Q (π y) : Module.End F U)
  have hq : Squarefree q := hy.minpoly_squarefree
  have hc : Continuous fun z : ↥d.G => ((specP Q (π z) : U ≃ₗ[F] U) : Module.End F U) :=
    continuous_specP_toEnd hπ
  have hc1 : ((specP Q (π 1) : U ≃ₗ[F] U) : Module.End F U) = 1 := by
    rw [map_one, map_one]; rfl
  -- every `R z` gives `q(M P(π z)) = 0` with `P(π z)` commuting with `M`
  have hkey : ∀ z, R z → Commute M (specP Q (π z) : Module.End F U) ∧
      Polynomial.aeval (M * (specP Q (π z) : Module.End F U)) q = 0 := fun z hz => by
    obtain ⟨hzs, a, ha, k, hyk⟩ := hR z hz
    refine ⟨?_, ?_⟩
    · have := congrArg (fun g => ((specP Q (π g) : U ≃ₗ[F] U) : Module.End F U)) hzs
      simp only [map_mul π, coe_specP_mul] at this
      exact this.symm
    · have e := coe_specP_mul_conj d π hAG ha k (s * z)
      rw [← hyk, map_mul π, coe_specP_mul] at e
      refine aeval_eq_zero_of_aeval_conj (specPUnit Q (π k)) ?_
      rw [← e]
      exact minpoly.aeval F _
  have hev := eventually_eq_one_of_frequently hq
    (specPUnit Q (π s)).isUnit (Filter.frequently_iff.mpr fun {𝒩} h𝒩 => by
      obtain ⟨z, hz, hRz⟩ := hfreq _ (hc.continuousAt.preimage_mem_nhds (hc1 ▸ h𝒩))
      exact ⟨_, hz, hkey z hRz⟩)
  filter_upwards [hc.continuousAt.preimage_mem_nhds (hc1 ▸ hev)] with z hz hRz
  obtain ⟨h1, h2⟩ := hkey z hRz
  have e : ((specP Q (π z) : U ≃ₗ[F] U) : Module.End F U) = 1 := (hz h1 h2).trans hc1
  exact LinearEquiv.ext fun v => LinearMap.congr_fun e v

/-- `s = a' (k⁻¹ y k)` when `y = a (k (s z) k⁻¹)` with `a, z` central. -/
theorem eq_mul_conj_of_eq_mul_conj_mul {a z k s y : ↥d.G} (ha : a ∈ Subgroup.center ↥d.G)
    (hz : z ∈ Subgroup.center ↥d.G) (hy : y = a * (k * (s * z) * k⁻¹)) :
    s = (a⁻¹ * z⁻¹) * (k⁻¹ * y * k⁻¹⁻¹) := by
  have hca : ∀ g, g * a = a * g := fun g => Subgroup.mem_center_iff.mp ha g
  have hcz : ∀ g, g * z = z * g := fun g => Subgroup.mem_center_iff.mp hz g
  subst hy
  have hka : k⁻¹ * a * k = a := by rw [mul_assoc, ← hca k, inv_mul_cancel_left]
  have e1 : k⁻¹ * (a * (k * (s * z) * k⁻¹)) * k⁻¹⁻¹ = a * (s * z) := by
    calc k⁻¹ * (a * (k * (s * z) * k⁻¹)) * k⁻¹⁻¹ = (k⁻¹ * a * k) * (s * z) := by group
      _ = a * (s * z) := by rw [hka]
  rw [e1]
  calc s = z⁻¹ * (z * s) := by group
    _ = z⁻¹ * (s * z) := by rw [hcz s]
    _ = a⁻¹ * (a * z⁻¹) * (s * z) := by group
    _ = a⁻¹ * (z⁻¹ * a) * (s * z) := by rw [hca z⁻¹]
    _ = a⁻¹ * z⁻¹ * (a * (s * z)) := by group

/-- **BP (11.1.2) for `W`, `V` not hyperbolic planes.**  A semisimple `s ∈ G(F)` either has an
invariant clopen neighbourhood disjoint from `H(F)`, or is `A_G(F)`-conjugate to `diag x`,
`x = s_W`.

Suppose every invariant clopen `Ω(ω) ∋ s` of
`exists_isInvariantClopen_forall_eq_AG_mul_conj_mul_expA` meets `H(F)`.  (1) Then every
invariant clopen `Ω₁ ∋ s` contains `diag x`: for `ω` small, a point of `Ω(ω) ∩ H(F)` gives a
point `diag t` of `Ω(ω)` (`diag_fst_mem_of_mem_H`), `diag t = a k (s z) k⁻¹` with `s z ∈ Ω₁` near
`s`; as `a = (c₁, c₂)`, `diag(s_W z_W)` is in `Ω₁` and near `diag x`, and `Ω₁` is closed.
(2) So `diag x = a k (s z) k⁻¹` with `z ∈ e^{ω}`, `ω` arbitrarily small; the Taylor step (`eventually_specP_eq_one_of_conj`) on `W` and on `V` makes `P(z) = 1`, i.e.
`z ∈ A_G(F)`, for `ω` small enough. -/
theorem exists_isInvariantClopen_disjoint_H_or (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) {s : ↥d.G} (hs : IsSS F ((s : d.ambientˣ) : d.ambient)) :
    (∃ Ω, IsInvariantClopen d Ω ∧ s ∈ Ω ∧ ∀ h ∈ d.H, h ∉ Ω) ∨
      ∃ a ∈ d.AG, ∃ k : ↥d.G, s = a * (k * d.diag (d.fst s) * k⁻¹) := by
  refine or_iff_not_imp_left.mpr fun hA => ?_
  have hmeet : ∀ {Ω}, IsInvariantClopen d Ω → s ∈ Ω → ∃ h ∈ d.H, h ∈ Ω := fun {Ω} hΩ hsΩ => by
    by_contra h'
    exact hA ⟨Ω, hΩ, hsΩ, fun h hH hhΩ => h' ⟨h, hH, hhΩ⟩⟩
  set x := d.fst s with hxdef
  have hfd : ∀ t, d.fst (d.diag t) = t := fun _ => rfl
  -- (1) every invariant clopen neighbourhood of `s` contains `diag x`
  have hstep : ∀ Ω₁, IsInvariantClopen d Ω₁ → s ∈ Ω₁ → d.diag x ∈ Ω₁ := by
    intro Ω₁ hΩ₁ hsΩ₁
    rw [← hΩ₁.2.1.closure_eq]
    refine mem_closure_iff_nhds.mpr fun N hN => ?_
    have hcont : Continuous fun y : ↥d.G => d.diag (d.fst y) :=
      (continuous_diag d).comp d.continuous_fst
    have hVs : Ω₁ ∩ (fun y : ↥d.G => d.diag (d.fst y)) ⁻¹' N ∈ 𝓝 s :=
      inter_mem (hΩ₁.1.mem_nhds hsΩ₁) (hcont.continuousAt.preimage_mem_nhds hN)
    obtain ⟨Ω₀, hΩ₀, hsΩ₀, hrep⟩ :=
      GGPData.exists_isInvariantClopen_forall_eq_AG_mul_conj_mul_expA d s hs
        (eventually_mul_expA_mem (F := F) hVs)
    obtain ⟨h, hH, hhΩ₀⟩ := hmeet hΩ₀ hsΩ₀
    obtain ⟨a, ha, k, z, -, hdeq, Y, hY, -, hz⟩ := hrep _ (diag_fst_mem_of_mem_H d hΩ₀ hH hhΩ₀)
    have hszV : s * z ∈ Ω₁ ∩ (fun y : ↥d.G => d.diag (d.fst y)) ⁻¹' N := hY (s * z) (by simp [hz])
    have hd1 : d.diag (d.fst h) ∈ Ω₁ := by
      rw [hdeq]; exact (hΩ₁.mul_conj_mem_iff d ha k _).mpr hszV.1
    obtain ⟨c₁, c₂, rfl⟩ := d.exists_eq_scalarPair_of_mem_AG hW hV ha
    have hfh : d.fst h = scalarGSpin d.QW c₁ * (d.fst k * d.fst (s * z) * (d.fst k)⁻¹) := by
      have := congrArg d.fst hdeq
      rw [hfd] at this
      rw [this, map_mul, map_mul, map_mul, map_inv]
      rfl
    have hfst : d.diag (d.fst h) = d.diag (scalarGSpin d.QW c₁) *
        (d.diag (d.fst k) * d.diag (d.fst (s * z)) * (d.diag (d.fst k))⁻¹) := by
      rw [hfh, map_mul, map_mul, map_mul, map_inv]
    refine ⟨d.diag (d.fst (s * z)), hszV.2, ?_⟩
    rw [hfst] at hd1
    exact (hΩ₁.mul_conj_mem_iff d (diag_scalarGSpin_mem_AG d c₁) _ _).mp hd1
  -- (2) the Taylor step
  set R : ↥d.G → Prop := fun z =>
    z * s = s * z ∧ ∃ a ∈ d.AG, ∃ k : ↥d.G, d.diag x = a * (k * (s * z) * k⁻¹) with hRdef
  have hfreq : ∀ O ∈ 𝓝 (1 : ↥d.G), ∃ z ∈ O, R z := fun O hO => by
    obtain ⟨Ω₁, hΩ₁, hsΩ₁, hrep⟩ :=
      GGPData.exists_isInvariantClopen_forall_eq_AG_mul_conj_mul_expA d s hs
        (eventually_mul_expA_mem (F := F) hO)
    obtain ⟨a, ha, k, z, hzs, hdeq, Y, hY, -, hz⟩ := hrep _ (hstep Ω₁ hΩ₁ hsΩ₁)
    exact ⟨z, hY z (by simp [hz]), hzs, a, ha, k, hdeq⟩
  have hxW := isSS_algHom (AlgHom.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) hs
  have hxW' : IsSS F (((x : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := hxW
  have hdV := isSS_algHom (AlgHom.snd F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV))
    (isSS_diag_of_isSS d hxW')
  have hdV' : IsSS F (((d.snd (d.diag x) : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) :
      CliffordAlgebra d.QV) := hdV
  have hevW := eventually_specP_eq_one_of_conj d d.fst d.continuous_fst
    (fun a ha => congrArg Subtype.val (d.Pbar_fst_eq_one_of_mem_AG hW ha))
    (isSemisimple_specP_of_isSS d.QW x hxW') (s := s) (y := d.diag x) R (fun z hz => hz) hfreq
  have hevV := eventually_specP_eq_one_of_conj d d.snd d.continuous_snd
    (fun a ha => congrArg Subtype.val (d.Pbar_snd_eq_one_of_mem_AG hV ha))
    (isSemisimple_specP_of_isSS d.QV _ hdV') (s := s) (y := d.diag x) R (fun z hz => hz) hfreq
  obtain ⟨z, hz, hRz⟩ := hfreq _ (hevW.and hevV)
  obtain ⟨hzs, a, ha, k, hdeq⟩ := hRz
  have hzAG : z ∈ d.AG := by
    have h1 := hz.1 ⟨hzs, a, ha, k, hdeq⟩
    have h2 := hz.2 ⟨hzs, a, ha, k, hdeq⟩
    rw [← MonoidHom.mem_ker, ker_specP d.nondeg] at h1
    rw [← MonoidHom.mem_ker, ker_specP d.nondeg_QV] at h2
    obtain ⟨c₁, hc₁⟩ := h1
    obtain ⟨c₂, hc₂⟩ := h2
    refine ⟨(d.fst z, d.snd z), ⟨?_, ?_⟩, d.pair_fst_snd z⟩
    · rw [← hc₁]; exact scalarGSpin_mem_splitCentralGSpin _ c₁
    · rw [← hc₂]; exact scalarGSpin_mem_splitCentralGSpin _ c₂
  refine ⟨a⁻¹ * z⁻¹, d.AG.mul_mem (d.AG.inv_mem ha) (d.AG.inv_mem hzAG), k⁻¹, ?_⟩
  exact eq_mul_conj_of_eq_mul_conj_mul d (d.AG_le_center ha) (d.AG_le_center hzAG) hdeq

end Closedness

end GSpinGGP
