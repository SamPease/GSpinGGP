/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DescentClassMatch

/-!
# Semisimple descent of the geometric multiplicity `m_{geom,s}`

Assembling the conjugation invariance (`TraceFormula/DescentConjugation.lean`), torus-level
integrand factorization (`TraceFormula/FixTorusIntegral.lean`), and class matching with exact
overlap weights (`TraceFormula/DescentClassMatch.lean`), we prove the semisimple descent identity
for `m_{geom,s}(θ)` at a semisimple `x ∈ GSpin(W)(F)` with `W'_x` nondegenerate (Thesis
Prop. 12.1.1(i), semisimple-descent part; BP Astérisque 418, §11.2, (11.2.10)–(11.2.11);
Waldspurger 2010, §§7–8):

For `θ ∈ QC(G, χ⁻¹)` vanishing on regular elements off the invariant clopen `Ω` of
`exists_descentDomain`, and `s > 0`,
```
m_{geom,s}(θ) = |C_x|⁻¹ ∑_{[S] ∈ TxGammaClass(x, U)} |W_{T_x}(S)|⁻¹
  ∫_{b ∈ S/A} 1_{b ∈ U ∩ S_♮} D^G(b)^{1/2} Δ(b)^{s − 1/2} m'_{geom,s}(θ'_b) db,
```
where `C_x = N^±(x)/Z(x)` (`|C_x| ∈ {1, 2}`), `d' = d.restrictFix x hx`, and
`θ'_b(g') = 1_{ω'}(g') θ(fixEmbed(g') · diag b)`.

The factor `|C_x|⁻¹` does not appear in the printed (12.1.7): it accounts for the elements of
`GSpin(W)(F)` that conjugate `x` to `−x` (`N^±(x) ⊋ Z(x)`), which identify tori classes and enter
the Weyl groups taken in the full normalizer; `|C_x| = 1` when there is no such element.

* `gammaIntegrand_eq_sum_descentPiece`: pointwise partition-of-unity expansion of `gammaIntegrand`
  on `T/A`.
* `integral_descentPiece_eq_descentDomain`: change of variables on `T/A` identifying each piece
  integral with the cut-off integral on `μ(T') ⊔ S`, independent of `w ∈ W(T)`.
* `weylCard_inv_mul_torusIntegral_eq_sum_fiber`: integrating over `T/A` and cancelling `|W(T)|`.
* `mGeomS_eq_sum_txGammaClass_integral`: summing over `GammaClass d`, applying the torus-level
  iterated integral identity, and swapping the finite `GammaClass d'` sum inside `∫_{S/A}`.
* `mGeomS_eq_delta_mul_sum_txGammaClass_integral`: pulling out the constant factor `Δ(x)^{s−1/2}`
  when `Δ(u) = Δ(x)` on `U ∩ T_x`.
* `mGeomS_descent_of_exists_descentDomain`: direct wrapper accepting the clauses of
  `exists_descentDomain`.
-/

noncomputable section

open CliffordAlgebra Filter Topology MeasureTheory

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-! ## 1. Piece-by-piece integration on `T/A` -/

/-- **Pointwise partition-of-unity expansion of `gammaIntegrand` on `T/A`**: when `θ` vanishes on
regular elements off the closed set `Ω`, multiplying `gammaIntegrand` by the weight sum from
`sum_weight_descentPiece_eq_one` recovers `gammaIntegrand` at every coset `q ∈ T/A`. -/
theorem gammaIntegrand_eq_sum_descentPiece (ψ : NontrivialAddChar F)
    {ω' : Set ↥(d.restrictFix x hx).G} {U : Set ↥(GSpin d.QW)} {Ω : Set ↥d.G}
    (hΩc : IsClosed Ω) {θ : ↥d.G → ℂ} (hθ0 : ∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0)
    (hD : d.DescentDomainProps hx ω' U Ω)
    (Φ : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U → GammaClass d)
    (hΦ_mk : ∀ (T' : (d.restrictFix x hx).GammaTorus) (S : d.TxGammaTorus x U)
      (hΓ : ∃ y, d.IsGammaElt y ∧ d.torusOf y =
        T'.val.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S.val),
      Φ (Quot.mk (d.restrictFix x hx).TorusConj T', Quot.mk (d.TxTorusConj x U) S) =
        Quot.mk d.TorusConj ⟨T'.val.map
          (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S.val, hΓ⟩)
    (hΦ_pm : ∀ r p, Φ (d.pmAct hx hD.hxss hD.hUpm r p) = Φ p)
    (c : GammaClass d)
    (gOf : ∀ _p : {p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U // Φ p = c},
      ↥(GSpin d.QW))
    (hgOf : ∀ p, (Quot.out p.val.1).val.map
        (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ (Quot.out p.val.2).val =
      (Quot.out c).val.map (MulAut.conj (gOf p)).toMonoidHom)
    [Fintype {p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U // Φ p = c}]
    [Fintype (d.WeylQuot (Quot.out c).val)]
    (q : d.TorusQuot (Quot.out c).val)
    [∀ p w, Decidable (q ∈ d.descentPiece hx ω' U (Quot.out c).val (gOf p) w)]
    (s : ℝ) :
    gammaIntegrand ψ d θ (Quot.out c).val s
        ((Quotient.out q : ↥(Quot.out c).val) : ↥(GSpin d.QW)) =
      ∑ p : {p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U // Φ p = c},
        ∑ w : d.WeylQuot (Quot.out c).val,
          if q ∈ d.descentPiece hx ω' U (Quot.out c).val (gOf p) w then
            ((Nat.card (d.pmQuot x) * weylCard (d.restrictFix x hx) p.val.1 *
              d.txWeylCard x U p.val.2 : ℕ) : ℂ)⁻¹ *
              gammaIntegrand ψ d θ (Quot.out c).val s
                ((Quotient.out q : ↥(Quot.out c).val) : ↥(GSpin d.QW))
          else 0 := by
  let t : ↥(GSpin d.QW) := (Quotient.out q : ↥(Quot.out c).val)
  by_cases h : d.IsGammaElt t ∧ d.torusOf t = (Quot.out c).val ∧ d.diag t ∈ Ω
  · have hsum := d.sum_weight_descentPiece_eq_one hx hD Φ hΦ_mk hΦ_pm c gOf hgOf q
      h.1 h.2.1 h.2.2
    have hmul : ∀ (p : {p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U // Φ p = c})
        (w : d.WeylQuot (Quot.out c).val),
        (if q ∈ d.descentPiece hx ω' U (Quot.out c).val (gOf p) w then
          ((Nat.card (d.pmQuot x) * weylCard (d.restrictFix x hx) p.val.1 *
            d.txWeylCard x U p.val.2 : ℕ) : ℂ)⁻¹ *
            gammaIntegrand ψ d θ (Quot.out c).val s t else 0) =
        (if q ∈ d.descentPiece hx ω' U (Quot.out c).val (gOf p) w then
          ((Nat.card (d.pmQuot x) * weylCard (d.restrictFix x hx) p.val.1 *
            d.txWeylCard x U p.val.2 : ℕ) : ℂ)⁻¹ else 0) *
          gammaIntegrand ψ d θ (Quot.out c).val s t := fun p w => by
      split_ifs <;> simp
    change gammaIntegrand ψ d θ (Quot.out c).val s t =
      ∑ p : {p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U // Φ p = c},
        ∑ w : d.WeylQuot (Quot.out c).val,
          if q ∈ d.descentPiece hx ω' U (Quot.out c).val (gOf p) w then
            ((Nat.card (d.pmQuot x) * weylCard (d.restrictFix x hx) p.val.1 *
              d.txWeylCard x U p.val.2 : ℕ) : ℂ)⁻¹ *
              gammaIntegrand ψ d θ (Quot.out c).val s t
          else 0
    simp_rw [hmul]
    simp_rw [← Finset.sum_mul]
    rw [hsum, one_mul]
  · have hzero : gammaIntegrand ψ d θ (Quot.out c).val s t = 0 := by
      by_cases hnat : d.IsGammaElt t ∧ d.torusOf t = (Quot.out c).val
      · have hΩ : d.diag t ∉ Ω := fun hmem => h ⟨hnat.1, hnat.2, hmem⟩
        exact d.gammaIntegrand_eq_zero_of_notMem ψ hΩc hθ0 (Quot.out c).val s hΩ
      · unfold gammaIntegrand
        simp only [hnat, ↓reduceIte]
    change gammaIntegrand ψ d θ (Quot.out c).val s t =
      ∑ p : {p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U // Φ p = c},
        ∑ w : d.WeylQuot (Quot.out c).val,
          if q ∈ d.descentPiece hx ω' U (Quot.out c).val (gOf p) w then
            ((Nat.card (d.pmQuot x) * weylCard (d.restrictFix x hx) p.val.1 *
              d.txWeylCard x U p.val.2 : ℕ) : ℂ)⁻¹ *
              gammaIntegrand ψ d θ (Quot.out c).val s t
          else 0
    simp only [hzero, mul_zero, ite_self, Finset.sum_const_zero]

private lemma map_conj_mul_normalizer_eq {G : Type*} [Group G] (T : Subgroup G) (g : G)
    (n : ↥(Subgroup.normalizer (T : Set G))) :
    T.map (MulAut.conj (g * n.val)).toMonoidHom = T.map (MulAut.conj g).toMonoidHom := by
  have hn : T.map (MulAut.conj n.val).toMonoidHom = T := by
    ext y
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    refine ⟨fun ⟨a, ha, hae⟩ => hae ▸ (n.property a).mp ha, fun hy => ?_⟩
    refine ⟨n.val⁻¹ * y * n.val, ?_, by group⟩
    have h1 := (n.property (n.val⁻¹ * y * n.val)).mpr
    have heq : n.val * (n.val⁻¹ * y * n.val) * n.val⁻¹ = y := by group
    rw [heq] at h1; exact h1 hy
  calc T.map (MulAut.conj (g * n.val)).toMonoidHom
      = (T.map (MulAut.conj n.val).toMonoidHom).map (MulAut.conj g).toMonoidHom := by
        rw [Subgroup.map_map]; congr 1; apply MonoidHom.ext; intro a
        change (g * n.val) * a * (g * n.val)⁻¹ = g * (n.val * a * n.val⁻¹) * g⁻¹; group
    _ = T.map (MulAut.conj g).toMonoidHom := by rw [hn]

/-- **Change of variables for a single piece `P(g, w)`**: conjugating `T` by `g * out w` moves the
integral over `q ∈ P(g, w)` on `T/A` to the integral over `descentDomain hx ω' U` on
`K = g T g⁻¹`, independently of `w ∈ W(T)`. -/
theorem integral_descentPiece_eq_descentDomain (ψ : NontrivialAddChar F)
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    {ω' : Set ↥(d.restrictFix x hx).G} {U : Set ↥(GSpin d.QW)}
    (hUsc : ∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U)
    (T K : Subgroup ↥(GSpin d.QW)) (g : ↥(GSpin d.QW))
    (hg : K = T.map (MulAut.conj g).toMonoidHom)
    (w : d.WeylQuot T) (s : ℝ)
    [DecidablePred (· ∈ d.descentPiece hx ω' U T g w)]
    [DecidablePred (· ∈ d.descentDomain hx ω' U)] :
    letI : MeasurableSpace (d.TorusQuot T) := borel _
    letI : MeasurableSpace (d.TorusQuot K) := borel _
    haveI : BorelSpace (d.TorusQuot T) := ⟨rfl⟩
    haveI : BorelSpace (d.TorusQuot K) := ⟨rfl⟩
    ∫ q : d.TorusQuot T,
        (if q ∈ d.descentPiece hx ω' U T g w then
          gammaIntegrand ψ d θ T s ((Quotient.out q : ↥T) : ↥(GSpin d.QW)) else 0)
        ∂(probHaar (d.TorusQuot T)) =
      ∫ q' : d.TorusQuot K,
        (if ((Quotient.out q' : ↥K) : ↥(GSpin d.QW)) ∈ d.descentDomain hx ω' U then
          gammaIntegrand ψ d θ K s ((Quotient.out q' : ↥K) : ↥(GSpin d.QW)) else 0)
        ∂(probHaar (d.TorusQuot K)) := by
  subst hg
  let n := Quotient.out w
  have hgn : T.map (MulAut.conj (g * n.val)).toMonoidHom = T.map (MulAut.conj g).toMonoidHom :=
    map_conj_mul_normalizer_eq T g n
  let _ : MeasurableSpace (d.TorusQuot T) := borel _
  have _ : BorelSpace (d.TorusQuot T) := ⟨rfl⟩
  let _ : MeasurableSpace (d.TorusQuot (T.map (MulAut.conj g).toMonoidHom)) := borel _
  have _ : BorelSpace (d.TorusQuot (T.map (MulAut.conj g).toMonoidHom)) := ⟨rfl⟩
  let _ : MeasurableSpace (d.TorusQuot (T.map (MulAut.conj (g * n.val)).toMonoidHom)) := borel _
  have _ : BorelSpace (d.TorusQuot (T.map (MulAut.conj (g * n.val)).toMonoidHom)) := ⟨rfl⟩
  let f : ↥(GSpin d.QW) → ℂ := fun t =>
    if t ∈ d.descentDomain hx ω' U then
      gammaIntegrand ψ d θ (T.map (MulAut.conj (g * n.val)).toMonoidHom) s t
    else 0
  have hf_inv : ∀ t ∈ T.map (MulAut.conj (g * n.val)).toMonoidHom, ∀ c : Fˣ,
      f (t * scalarGSpin d.QW c) = f t := fun t _ c => by
    simp only [f, d.mul_scalar_mem_descentDomain_iff hx hUsc]
    split_ifs
    · rw [← (scalarGSpin_commute d.QW c t).eq, gammaIntegrand_scalar_mul_of_mem_QC ψ d hθ]
    · rfl
  have hcov := d.integral_torusQuot_conj_eq T (g * n.val) f hf_inv
  have hL : ∫ q : d.TorusQuot T,
        (if q ∈ d.descentPiece hx ω' U T g w then
          gammaIntegrand ψ d θ T s ((Quotient.out q : ↥T) : ↥(GSpin d.QW)) else 0)
        ∂(probHaar (d.TorusQuot T)) =
      ∫ q : d.TorusQuot T, f ((g * n.val) * ((Quotient.out q : ↥T) : ↥(GSpin d.QW)) *
          (g * n.val)⁻¹) ∂(probHaar (d.TorusQuot T)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    have hmem : q ∈ d.descentPiece hx ω' U T g w ↔
        (g * n.val) * ((Quotient.out q : ↥T) : ↥(GSpin d.QW)) * (g * n.val)⁻¹ ∈
          d.descentDomain hx ω' U := Iff.rfl
    simp only [f]
    rw [if_congr hmem (d.gammaIntegrand_conj ψ (hθ.1 ψ) T s (g * n.val) _).symm rfl]
  rw [hL, ← hcov]
  clear hcov hL hf_inv
  simp only [f]
  revert hgn
  generalize T.map (MulAut.conj (g * n.val)).toMonoidHom = K₁
  rintro rfl
  rfl

/-- **Fibre identity for a single `Γ`-class `c ∈ GammaClass d`**: integrating the partition of
unity over `T/A` and summing over `w ∈ W(T)` cancels `|W(T)|⁻¹`, leaving the sum over the fibre
`Φ⁻¹(c)` of the weighted cut-off integrals on `μ(T') ⊔ S`. -/
theorem weylCard_inv_mul_torusIntegral_eq_sum_fiber (ψ : NontrivialAddChar F)
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    {ω' : Set ↥(d.restrictFix x hx).G} (hω'o : IsOpen ω')
    (hω'sc : ∀ (c : Fˣ) (g : ↥(d.restrictFix x hx).G),
      g ∈ ω' → g * (d.restrictFix x hx).diag (scalarGSpin (d.restrictFix x hx).QW c) ∈ ω')
    {U : Set ↥(GSpin d.QW)} (hUoT : IsOpen (Subtype.val ⁻¹' U : Set ↥(d.torusOf x)))
    {Ω : Set ↥d.G} (hΩc : IsClosed Ω)
    (hθ0 : ∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0)
    (hD : d.DescentDomainProps hx ω' U Ω)
    (Φ : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U → GammaClass d)
    (hΦ_mk : ∀ (T' : (d.restrictFix x hx).GammaTorus) (S : d.TxGammaTorus x U)
      (hΓ : ∃ y, d.IsGammaElt y ∧ d.torusOf y =
        T'.val.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S.val),
      Φ (Quot.mk (d.restrictFix x hx).TorusConj T', Quot.mk (d.TxTorusConj x U) S) =
        Quot.mk d.TorusConj ⟨T'.val.map
          (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ S.val, hΓ⟩)
    (hΦ_pm : ∀ r p, Φ (d.pmAct hx hD.hxss hD.hUpm r p) = Φ p)
    (c : GammaClass d)
    (gOf : ∀ _p : {p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U // Φ p = c},
      ↥(GSpin d.QW))
    (hgOf : ∀ p, (Quot.out p.val.1).val.map
        (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ (Quot.out p.val.2).val =
      (Quot.out c).val.map (MulAut.conj (gOf p)).toMonoidHom)
    [Fintype {p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U // Φ p = c}]
    [DecidablePred (· ∈ d.descentDomain hx ω' U)]
    {s : ℝ} (hs : 0 < s) :
    ((weylCard d c : ℂ))⁻¹ * torusIntegral ψ d θ (Quot.out c).val s =
      ∑ p : {p : GammaClass (d.restrictFix x hx) × d.TxGammaClass x U // Φ p = c},
        let K := (Quot.out p.val.1).val.map
          (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔ (Quot.out p.val.2).val
        letI : MeasurableSpace (d.TorusQuot K) := borel _
        haveI : BorelSpace (d.TorusQuot K) := ⟨rfl⟩
        ((Nat.card (d.pmQuot x) * weylCard (d.restrictFix x hx) p.val.1 *
          d.txWeylCard x U p.val.2 : ℕ) : ℂ)⁻¹ *
          ∫ q' : d.TorusQuot K,
            (if ((Quotient.out q' : ↥K) : ↥(GSpin d.QW)) ∈ d.descentDomain hx ω' U then
              gammaIntegrand ψ d θ K s ((Quotient.out q' : ↥K) : ↥(GSpin d.QW)) else 0)
            ∂(probHaar (d.TorusQuot K)) := by
  classical
  let d' := d.restrictFix x hx
  let μ := GSpin.map (d.fixIsoW x) d'.nondeg
  let T := (Quot.out c).val
  have hWfin : Finite (d.WeylQuot T) := by
    obtain ⟨y, hyΓ, hyT⟩ := (Quot.out c).property
    rw [show T = d.torusOf y from hyT.symm]
    exact finite_weylQuot hyΓ
  let _ : Fintype (d.WeylQuot T) := Fintype.ofFinite _
  let _ : MeasurableSpace (d.TorusQuot T) := borel _
  have _ : BorelSpace (d.TorusQuot T) := ⟨rfl⟩
  have hintT : Integrable (fun q : d.TorusQuot T =>
      gammaIntegrand ψ d θ T s ((Quotient.out q : ↥T) : ↥(GSpin d.QW)))
      (probHaar (d.TorusQuot T)) :=
    isTorusIntegrable_of_mem_QC ψ d hθ T hs
  have hint_piece : ∀ (p : {p : GammaClass d' × d.TxGammaClass x U // Φ p = c})
      (w : d.WeylQuot T),
      Integrable (fun q : d.TorusQuot T =>
        if q ∈ d.descentPiece hx ω' U T (gOf p) w then
          ((Nat.card (d.pmQuot x) * weylCard d' p.val.1 * d.txWeylCard x U p.val.2 : ℕ) : ℂ)⁻¹ *
            gammaIntegrand ψ d θ T s ((Quotient.out q : ↥T) : ↥(GSpin d.QW))
        else 0) (probHaar (d.TorusQuot T)) := fun p w => by
    have hCT' : CompactSpace (d'.TorusQuot (Quot.out p.val.1).val) := by
      obtain ⟨y', hy'Γ, hy'T⟩ := (Quot.out p.val.1).property
      rw [← hy'T]; exact hy'Γ.2.2
    have hCS : CompactSpace (d.TorusQuot (Quot.out p.val.2).val) :=
      d.compactSpace_txGammaTorus (Quot.out p.val.2)
    have hopen : IsOpen (d.descentPiece hx ω' U T (gOf p) w) :=
      d.isOpen_descentPiece hx hω'o hω'sc hUoT hD.hUsc (Quot.out p.val.2).property.1 (hgOf p) w
    have hind := (hintT.const_mul
      (((Nat.card (d.pmQuot x) * weylCard d' p.val.1 *
        d.txWeylCard x U p.val.2 : ℕ) : ℂ)⁻¹)).indicator hopen.measurableSet
    refine hind.congr (Filter.Eventually.of_forall fun q => ?_)
    exact Set.indicator_apply _ _ q
  have htor : torusIntegral ψ d θ T s =
      ∑ p : {p : GammaClass d' × d.TxGammaClass x U // Φ p = c},
        ∑ w : d.WeylQuot T,
          ∫ q : d.TorusQuot T,
            (if q ∈ d.descentPiece hx ω' U T (gOf p) w then
              ((Nat.card (d.pmQuot x) * weylCard d' p.val.1 *
                d.txWeylCard x U p.val.2 : ℕ) : ℂ)⁻¹ *
                gammaIntegrand ψ d θ T s ((Quotient.out q : ↥T) : ↥(GSpin d.QW))
            else 0) ∂(probHaar (d.TorusQuot T)) := by
    unfold torusIntegral
    calc ∫ q : d.TorusQuot T,
            gammaIntegrand ψ d θ T s ((Quotient.out q : ↥T) : ↥(GSpin d.QW))
            ∂(probHaar (d.TorusQuot T))
        = ∫ q : d.TorusQuot T,
            (∑ p : {p : GammaClass d' × d.TxGammaClass x U // Φ p = c},
              ∑ w : d.WeylQuot T,
                if q ∈ d.descentPiece hx ω' U T (gOf p) w then
                  ((Nat.card (d.pmQuot x) * weylCard d' p.val.1 *
                    d.txWeylCard x U p.val.2 : ℕ) : ℂ)⁻¹ *
                    gammaIntegrand ψ d θ T s ((Quotient.out q : ↥T) : ↥(GSpin d.QW))
                else 0) ∂(probHaar (d.TorusQuot T)) :=
          integral_congr_ae (Filter.Eventually.of_forall fun q =>
            d.gammaIntegrand_eq_sum_descentPiece hx ψ hΩc hθ0 hD Φ hΦ_mk hΦ_pm c gOf hgOf q s)
      _ = ∑ p : {p : GammaClass d' × d.TxGammaClass x U // Φ p = c},
            ∫ q : d.TorusQuot T,
              (∑ w : d.WeylQuot T,
                if q ∈ d.descentPiece hx ω' U T (gOf p) w then
                  ((Nat.card (d.pmQuot x) * weylCard d' p.val.1 *
                    d.txWeylCard x U p.val.2 : ℕ) : ℂ)⁻¹ *
                    gammaIntegrand ψ d θ T s ((Quotient.out q : ↥T) : ↥(GSpin d.QW))
                else 0) ∂(probHaar (d.TorusQuot T)) :=
          integral_finsetSum _ fun p _ => integrable_finsetSum _ fun w _ => hint_piece p w
      _ = _ := Finset.sum_congr rfl fun p _ =>
          integral_finsetSum _ fun w _ => hint_piece p w
  have hterm : ∀ (p : {p : GammaClass d' × d.TxGammaClass x U // Φ p = c})
      (w : d.WeylQuot T),
      let K := (Quot.out p.val.1).val.map μ ⊔ (Quot.out p.val.2).val
      letI : MeasurableSpace (d.TorusQuot K) := borel _
      haveI : BorelSpace (d.TorusQuot K) := ⟨rfl⟩
      ∫ q : d.TorusQuot T,
        (if q ∈ d.descentPiece hx ω' U T (gOf p) w then
          ((Nat.card (d.pmQuot x) * weylCard d' p.val.1 * d.txWeylCard x U p.val.2 : ℕ) : ℂ)⁻¹ *
            gammaIntegrand ψ d θ T s ((Quotient.out q : ↥T) : ↥(GSpin d.QW))
        else 0) ∂(probHaar (d.TorusQuot T)) =
      ((Nat.card (d.pmQuot x) * weylCard d' p.val.1 * d.txWeylCard x U p.val.2 : ℕ) : ℂ)⁻¹ *
        ∫ q' : d.TorusQuot K,
          (if ((Quotient.out q' : ↥K) : ↥(GSpin d.QW)) ∈ d.descentDomain hx ω' U then
            gammaIntegrand ψ d θ K s ((Quotient.out q' : ↥K) : ↥(GSpin d.QW)) else 0)
          ∂(probHaar (d.TorusQuot K)) := fun p w => by
    let K := (Quot.out p.val.1).val.map μ ⊔ (Quot.out p.val.2).val
    let _ : MeasurableSpace (d.TorusQuot K) := borel _
    have _ : BorelSpace (d.TorusQuot K) := ⟨rfl⟩
    have hpull : ∀ q : d.TorusQuot T,
        (if q ∈ d.descentPiece hx ω' U T (gOf p) w then
          ((Nat.card (d.pmQuot x) * weylCard d' p.val.1 * d.txWeylCard x U p.val.2 : ℕ) : ℂ)⁻¹ *
            gammaIntegrand ψ d θ T s ((Quotient.out q : ↥T) : ↥(GSpin d.QW))
        else 0) =
        ((Nat.card (d.pmQuot x) * weylCard d' p.val.1 * d.txWeylCard x U p.val.2 : ℕ) : ℂ)⁻¹ *
          (if q ∈ d.descentPiece hx ω' U T (gOf p) w then
            gammaIntegrand ψ d θ T s ((Quotient.out q : ↥T) : ↥(GSpin d.QW)) else 0) := fun q => by
      split_ifs <;> simp
    simp_rw [hpull, integral_const_mul]
    congr 1
    exact d.integral_descentPiece_eq_descentDomain hx ψ hθ hD.hUsc T K (gOf p) (hgOf p) w s
  have hW_pos : 0 < weylCard d c := by
    obtain ⟨y, hyΓ, hyT⟩ := (Quot.out c).property
    change 0 < weylCardOf d (Quot.out c).val
    rw [← hyT]; exact weylCardOf_pos hyΓ
  have hW_card : (Fintype.card (d.WeylQuot T) : ℂ) = (weylCard d c : ℂ) := by
    congr 1
    rw [← Nat.card_eq_fintype_card]
    rfl
  rw [htor]
  have hsum : (∑ p : {p : GammaClass d' × d.TxGammaClass x U // Φ p = c},
        ∑ w : d.WeylQuot T,
          ∫ q : d.TorusQuot T,
            (if q ∈ d.descentPiece hx ω' U T (gOf p) w then
              ((Nat.card (d.pmQuot x) * weylCard d' p.val.1 *
                d.txWeylCard x U p.val.2 : ℕ) : ℂ)⁻¹ *
                gammaIntegrand ψ d θ T s ((Quotient.out q : ↥T) : ↥(GSpin d.QW))
            else 0) ∂(probHaar (d.TorusQuot T))) =
      (weylCard d c : ℂ) *
        ∑ p : {p : GammaClass d' × d.TxGammaClass x U // Φ p = c},
          let K := (Quot.out p.val.1).val.map μ ⊔ (Quot.out p.val.2).val
          letI : MeasurableSpace (d.TorusQuot K) := borel _
          haveI : BorelSpace (d.TorusQuot K) := ⟨rfl⟩
          ((Nat.card (d.pmQuot x) * weylCard d' p.val.1 *
            d.txWeylCard x U p.val.2 : ℕ) : ℂ)⁻¹ *
            ∫ q' : d.TorusQuot K,
              (if ((Quotient.out q' : ↥K) : ↥(GSpin d.QW)) ∈ d.descentDomain hx ω' U then
                gammaIntegrand ψ d θ K s ((Quotient.out q' : ↥K) : ↥(GSpin d.QW)) else 0)
              ∂(probHaar (d.TorusQuot K)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp_rw [hterm p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hW_card]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr hW_pos.ne'), one_mul]

/-! ## 2. Assembled semisimple descent identity for `m_{geom,s}` -/

open Classical in
/-- Integrability on `S/A` of the descended torus integral `b ↦ factor b * torusIntegral θ'_b T' s`
for a single `Γ`-torus `T'` of `d'`, obtained by Fubini from
`integrable_prod_gammaIntegrand_fixMap_mul_sup`. -/
private theorem integrable_descended_torusIntegral (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    {ω' : Set ↥(d.restrictFix x hx).G} (hω'o : IsOpen ω') (hω'c : IsClosed ω')
    (hω'sc : ∀ (c : Fˣ) (g : ↥(d.restrictFix x hx).G),
      g ∈ ω' → g * (d.restrictFix x hx).diag (scalarGSpin (d.restrictFix x hx).QW c) ∈ ω')
    (T' : Subgroup ↥(GSpin (d.restrictFix x hx).QW))
    (hT' : ∀ c : Fˣ, scalarGSpin (d.restrictFix x hx).QW c ∈ T')
    (S : Subgroup ↥(GSpin d.QW)) (hS : S ≤ d.torusOf x)
    [CompactSpace ((d.restrictFix x hx).TorusQuot T')] [CompactSpace (d.TorusQuot S)]
    {U : Set ↥(GSpin d.QW)} (hUoT : IsOpen (Subtype.val ⁻¹' U : Set ↥(d.torusOf x)))
    (hUsc : ∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U)
    (hUfix : ∀ b ∈ U, b ∈ d.torusOf x → fixedSub b = fixedSub x)
    (hdomU : ∀ (a : ↥(GSpin (d.restrictFix x hx).QW)) (b : ↥(GSpin d.QW)),
      b ∈ U → b ∈ d.torusOf x → (d.restrictFix x hx).diag a ∈ ω' →
      (∀ g : ↥d.G, g * d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * b) =
          d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * b) * g →
        g * d.diag x = d.diag x * g) ∧
      weylDisc d.lie ((d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * b) :
          ↥d.G) : d.ambientˣ) =
        weylDisc (d.restrictFix x hx).lie (((d.restrictFix x hx).diag a :
            ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) *
          weylDisc d.lie ((d.diag b : ↥d.G) : d.ambientˣ))
    {s : ℝ} (hs : 0 < s) :
    letI : MeasurableSpace (d.TorusQuot S) := borel _
    haveI : BorelSpace (d.TorusQuot S) := ⟨rfl⟩
    Integrable (fun q : d.TorusQuot S =>
      (if ((Quotient.out q : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
          d.IsGammaElt (Quotient.out q : ↥S) ∧ d.torusOf (Quotient.out q : ↥S) = S then
        ((Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥S) : ↥d.G) : d.ambientˣ)) *
          deltaGGP d (Quotient.out q : ↥S) ^ (s - 1 / 2) : ℝ) : ℂ)
      else 0) *
        torusIntegral ψ (d.restrictFix x hx)
          (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥S))) T' s)
      (probHaar (d.TorusQuot S)) := by
  let _ : MeasurableSpace ((d.restrictFix x hx).TorusQuot T') := borel _
  have _ : BorelSpace ((d.restrictFix x hx).TorusQuot T') := ⟨rfl⟩
  let _ : MeasurableSpace (d.TorusQuot S) := borel _
  have _ : BorelSpace (d.TorusQuot S) := ⟨rfl⟩
  have hprod := d.integrable_prod_gammaIntegrand_fixMap_mul_sup hx ψ hxss hθ ω' hω'o hω'c
    hω'sc T' hT' S hS U hUoT hUsc hUfix hdomU hs
  refine hprod.integral_prod_right.congr (Filter.Eventually.of_forall fun q => ?_)
  simp only
  rw [integral_const_mul]
  rfl

open Classical in
/-- Single-term rewriting of the weighted cut-off torus integral on `μ(T'_{c'}) ⊔ S_{cl}` into
an `S_{cl}/A` integral via
`integral_torusQuot_descentDomain_gammaIntegrand_fixMap_mul_sup_eq_torusIntegral`. -/
private theorem descentDomain_term_eq_integral (ψ : NontrivialAddChar F)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    {ω' : Set ↥(d.restrictFix x hx).G} (hω'o : IsOpen ω') (hω'c : IsClosed ω')
    (hω'sc : ∀ (c : Fˣ) (g : ↥(d.restrictFix x hx).G),
      g ∈ ω' → g * (d.restrictFix x hx).diag (scalarGSpin (d.restrictFix x hx).QW c) ∈ ω')
    {U : Set ↥(GSpin d.QW)} (hUoT : IsOpen (Subtype.val ⁻¹' U : Set ↥(d.torusOf x)))
    (hUsc : ∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U)
    (hUfix : ∀ b ∈ U, b ∈ d.torusOf x → fixedSub b = fixedSub x)
    (hdomU : ∀ (a : ↥(GSpin (d.restrictFix x hx).QW)) (b : ↥(GSpin d.QW)),
      b ∈ U → b ∈ d.torusOf x → (d.restrictFix x hx).diag a ∈ ω' →
      (∀ g : ↥d.G, g * d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * b) =
          d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * b) * g →
        g * d.diag x = d.diag x * g) ∧
      weylDisc d.lie ((d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * b) :
          ↥d.G) : d.ambientˣ) =
        weylDisc (d.restrictFix x hx).lie (((d.restrictFix x hx).diag a :
            ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) *
          weylDisc d.lie ((d.diag b : ↥d.G) : d.ambientˣ))
    {s : ℝ} (hs : 0 < s)
    (cl : d.TxGammaClass x U) (c' : GammaClass (d.restrictFix x hx)) :
    (let K := (Quot.out c').val.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔
      (Quot.out cl).val
     letI : MeasurableSpace (d.TorusQuot K) := borel _
     haveI : BorelSpace (d.TorusQuot K) := ⟨rfl⟩
     ((Nat.card (d.pmQuot x) * weylCard (d.restrictFix x hx) c' *
       d.txWeylCard x U cl : ℕ) : ℂ)⁻¹ *
       ∫ q' : d.TorusQuot K,
         (if ((Quotient.out q' : ↥K) : ↥(GSpin d.QW)) ∈ d.descentDomain hx ω' U then
           gammaIntegrand ψ d θ K s ((Quotient.out q' : ↥K) : ↥(GSpin d.QW)) else 0)
         ∂(probHaar (d.TorusQuot K))) =
      ((Nat.card (d.pmQuot x) : ℂ))⁻¹ * ((d.txWeylCard x U cl : ℂ))⁻¹ *
        letI : MeasurableSpace (d.TorusQuot (Quot.out cl).val) := borel _
        haveI : BorelSpace (d.TorusQuot (Quot.out cl).val) := ⟨rfl⟩
        ∫ q : d.TorusQuot (Quot.out cl).val,
          ((weylCard (d.restrictFix x hx) c' : ℂ))⁻¹ *
            ((if ((Quotient.out q : ↥(Quot.out cl).val) : ↥(GSpin d.QW)) ∈ U ∧
                d.IsGammaElt (Quotient.out q : ↥(Quot.out cl).val) ∧
                d.torusOf (Quotient.out q : ↥(Quot.out cl).val) = (Quot.out cl).val then
              ((Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥(Quot.out cl).val) : ↥d.G) :
                d.ambientˣ)) *
                deltaGGP d (Quotient.out q : ↥(Quot.out cl).val) ^ (s - 1 / 2) : ℝ) : ℂ)
            else 0) *
              torusIntegral ψ (d.restrictFix x hx)
                (ω'.indicator fun g' =>
                  θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥(Quot.out cl).val)))
                (Quot.out c').val s)
          ∂(probHaar (d.TorusQuot (Quot.out cl).val)) := by
  let d' := d.restrictFix x hx
  let μ := GSpin.map (d.fixIsoW x) d'.nondeg
  let S := (Quot.out cl).val
  let T' := (Quot.out c').val
  have hS : S ≤ d.torusOf x := (Quot.out cl).property.1
  have hSsc : ∀ a : Fˣ, scalarGSpin d.QW a ∈ S := d.scalar_mem_txGammaTorus (Quot.out cl)
  have _ : CompactSpace (d.TorusQuot S) := d.compactSpace_txGammaTorus (Quot.out cl)
  let _ : MeasurableSpace (d.TorusQuot S) := borel _
  have _ : BorelSpace (d.TorusQuot S) := ⟨rfl⟩
  have hT' : ∀ a : Fˣ, scalarGSpin d'.QW a ∈ T' := fun a => by
    obtain ⟨y', -, hy'T⟩ := (Quot.out c').property
    change scalarGSpin d'.QW a ∈ (Quot.out c').val
    exact hy'T ▸ d'.scalar_mem_torusOf y' a
  have _ : CompactSpace (d'.TorusQuot T') := by
    obtain ⟨y', hy'Γ, hy'T⟩ := (Quot.out c').property
    rw [show T' = d'.torusOf y' from hy'T.symm]; exact hy'Γ.2.2
  have hiter :
      (letI : MeasurableSpace (d.TorusQuot (T'.map μ ⊔ S)) := borel _
       haveI : BorelSpace (d.TorusQuot (T'.map μ ⊔ S)) := ⟨rfl⟩
       ∫ q' : d.TorusQuot (T'.map μ ⊔ S),
         (if ((Quotient.out q' : ↥(T'.map μ ⊔ S)) : ↥(GSpin d.QW)) ∈ d.descentDomain hx ω' U then
           gammaIntegrand ψ d θ (T'.map μ ⊔ S) s
             ((Quotient.out q' : ↥(T'.map μ ⊔ S)) : ↥(GSpin d.QW)) else 0)
         ∂(probHaar (d.TorusQuot (T'.map μ ⊔ S)))) =
      ∫ q : d.TorusQuot S,
        (if ((Quotient.out q : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
            d.IsGammaElt (Quotient.out q : ↥S) ∧ d.torusOf (Quotient.out q : ↥S) = S then
          ((Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥S) : ↥d.G) : d.ambientˣ)) *
            deltaGGP d (Quotient.out q : ↥S) ^ (s - 1 / 2) : ℝ) : ℂ)
        else 0) *
          torusIntegral ψ d'
            (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥S))) T' s
        ∂(probHaar (d.TorusQuot S)) :=
    d.integral_torusQuot_descentDomain_gammaIntegrand_fixMap_mul_sup_eq_torusIntegral
      hx ψ hxss hθ ω' hω'o hω'c hω'sc T' hT' S hS hSsc U hUoT hUsc hUfix hdomU hs
  have hwt : ((Nat.card (d.pmQuot x) * weylCard d' c' * d.txWeylCard x U cl : ℕ) : ℂ)⁻¹ =
      ((Nat.card (d.pmQuot x) : ℂ))⁻¹ * ((d.txWeylCard x U cl : ℂ))⁻¹ *
        ((weylCard d' c' : ℂ))⁻¹ := by
    push_cast; ring
  change ((Nat.card (d.pmQuot x) * weylCard d' c' * d.txWeylCard x U cl : ℕ) : ℂ)⁻¹ * _ = _
  rw [hiter, hwt, mul_assoc, ← integral_const_mul]

open Classical in
/-- For a fixed `cl ∈ TxGammaClass d x U`, summing the weighted cut-off torus integrals over
`c' ∈ GammaClass d'` gives the `S/A` integral of `D^G(b)^{1/2} Δ(b)^{s-1/2} m'_{geom,s}(θ'_b)`. -/
private theorem sum_gammaClass_descentDomain_eq_integral_mGeomS (ψ : NontrivialAddChar F)
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    {ω' : Set ↥(d.restrictFix x hx).G} (hω'o : IsOpen ω') (hω'c : IsClosed ω')
    (hω'sc : ∀ (c : Fˣ) (g : ↥(d.restrictFix x hx).G),
      g ∈ ω' → g * (d.restrictFix x hx).diag (scalarGSpin (d.restrictFix x hx).QW c) ∈ ω')
    {U : Set ↥(GSpin d.QW)} (hUoT : IsOpen (Subtype.val ⁻¹' U : Set ↥(d.torusOf x)))
    {Ω : Set ↥d.G} (hD : d.DescentDomainProps hx ω' U Ω)
    (hweyl : ∀ (a : ↥(GSpin (d.restrictFix x hx).QW)) (b : ↥(GSpin d.QW)),
      b ∈ U → b ∈ d.torusOf x → (d.restrictFix x hx).diag a ∈ ω' →
      weylDisc d.lie ((d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * b) :
          ↥d.G) : d.ambientˣ) =
        weylDisc (d.restrictFix x hx).lie (((d.restrictFix x hx).diag a :
            ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) *
          weylDisc d.lie ((d.diag b : ↥d.G) : d.ambientˣ))
    {s : ℝ} (hs : 0 < s)
    [Fintype (GammaClass (d.restrictFix x hx))]
    (cl : d.TxGammaClass x U) :
    (∑ c' : GammaClass (d.restrictFix x hx),
      let K := (Quot.out c').val.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔
        (Quot.out cl).val
      letI : MeasurableSpace (d.TorusQuot K) := borel _
      haveI : BorelSpace (d.TorusQuot K) := ⟨rfl⟩
      ((Nat.card (d.pmQuot x) * weylCard (d.restrictFix x hx) c' *
        d.txWeylCard x U cl : ℕ) : ℂ)⁻¹ *
        ∫ q' : d.TorusQuot K,
          (if ((Quotient.out q' : ↥K) : ↥(GSpin d.QW)) ∈ d.descentDomain hx ω' U then
            gammaIntegrand ψ d θ K s ((Quotient.out q' : ↥K) : ↥(GSpin d.QW)) else 0)
          ∂(probHaar (d.TorusQuot K))) =
      ((Nat.card (d.pmQuot x) : ℂ))⁻¹ * ((d.txWeylCard x U cl : ℂ))⁻¹ *
        letI : MeasurableSpace (d.TorusQuot (Quot.out cl).val) := borel _
        haveI : BorelSpace (d.TorusQuot (Quot.out cl).val) := ⟨rfl⟩
        ∫ q : d.TorusQuot (Quot.out cl).val,
          (if ((Quotient.out q : ↥(Quot.out cl).val) : ↥(GSpin d.QW)) ∈ U ∧
              d.IsGammaElt (Quotient.out q : ↥(Quot.out cl).val) ∧
              d.torusOf (Quotient.out q : ↥(Quot.out cl).val) = (Quot.out cl).val then
            ((Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥(Quot.out cl).val) : ↥d.G) :
              d.ambientˣ)) *
              deltaGGP d (Quotient.out q : ↥(Quot.out cl).val) ^ (s - 1 / 2) : ℝ) : ℂ)
          else 0) *
            mGeomS ψ (d.restrictFix x hx)
              (ω'.indicator fun g' =>
                θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥(Quot.out cl).val))) s
          ∂(probHaar (d.TorusQuot (Quot.out cl).val)) := by
  let d' := d.restrictFix x hx
  let μ := GSpin.map (d.fixIsoW x) d'.nondeg
  let S := (Quot.out cl).val
  have hS : S ≤ d.torusOf x := (Quot.out cl).property.1
  have _ : CompactSpace (d.TorusQuot S) := d.compactSpace_txGammaTorus (Quot.out cl)
  let _ : MeasurableSpace (d.TorusQuot S) := borel _
  have _ : BorelSpace (d.TorusQuot S) := ⟨rfl⟩
  have hdomU : ∀ (a : ↥(GSpin d'.QW)) (b : ↥(GSpin d.QW)), b ∈ U → b ∈ d.torusOf x →
      d'.diag a ∈ ω' →
      (∀ g : ↥d.G, g * d.diag (μ a * b) = d.diag (μ a * b) * g → g * d.diag x = d.diag x * g) ∧
      weylDisc d.lie ((d.diag (μ a * b) : ↥d.G) : d.ambientˣ) =
        weylDisc d'.lie ((d'.diag a : ↥d'.G) : d'.ambientˣ) *
          weylDisc d.lie ((d.diag b : ↥d.G) : d.ambientˣ) := fun a b hbU hbT haω =>
    ⟨hD.hcent a b hbU hbT haω, hweyl a b hbU hbT haω⟩
  have hint_c' : ∀ c' : GammaClass d',
      Integrable (fun q : d.TorusQuot S =>
        ((weylCard d' c' : ℂ))⁻¹ *
          ((if ((Quotient.out q : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
              d.IsGammaElt (Quotient.out q : ↥S) ∧ d.torusOf (Quotient.out q : ↥S) = S then
            ((Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥S) : ↥d.G) : d.ambientˣ)) *
              deltaGGP d (Quotient.out q : ↥S) ^ (s - 1 / 2) : ℝ) : ℂ)
          else 0) *
            torusIntegral ψ d'
              (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥S)))
              (Quot.out c').val s))
        (probHaar (d.TorusQuot S)) := fun c' => by
    have hT' : ∀ a : Fˣ, scalarGSpin d'.QW a ∈ (Quot.out c').val := fun a => by
      obtain ⟨y', -, hy'T⟩ := (Quot.out c').property
      exact hy'T ▸ d'.scalar_mem_torusOf y' a
    have _ : CompactSpace (d'.TorusQuot (Quot.out c').val) := by
      obtain ⟨y', hy'Γ, hy'T⟩ := (Quot.out c').property
      rw [show (Quot.out c').val = d'.torusOf y' from hy'T.symm]; exact hy'Γ.2.2
    exact (d.integrable_descended_torusIntegral hx ψ hD.hxss hθ hω'o hω'c hω'sc
      (Quot.out c').val hT' S hS hUoT hD.hUsc hD.hUfix hdomU hs).const_mul _
  calc (∑ c' : GammaClass d',
        let K := (Quot.out c').val.map μ ⊔ S
        letI : MeasurableSpace (d.TorusQuot K) := borel _
        haveI : BorelSpace (d.TorusQuot K) := ⟨rfl⟩
        ((Nat.card (d.pmQuot x) * weylCard d' c' * d.txWeylCard x U cl : ℕ) : ℂ)⁻¹ *
          ∫ q' : d.TorusQuot K,
            (if ((Quotient.out q' : ↥K) : ↥(GSpin d.QW)) ∈ d.descentDomain hx ω' U then
              gammaIntegrand ψ d θ K s ((Quotient.out q' : ↥K) : ↥(GSpin d.QW)) else 0)
            ∂(probHaar (d.TorusQuot K)))
      = ∑ c' : GammaClass d',
          ((Nat.card (d.pmQuot x) : ℂ))⁻¹ * ((d.txWeylCard x U cl : ℂ))⁻¹ *
            ∫ q : d.TorusQuot S,
              ((weylCard d' c' : ℂ))⁻¹ *
                ((if ((Quotient.out q : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
                    d.IsGammaElt (Quotient.out q : ↥S) ∧ d.torusOf (Quotient.out q : ↥S) = S then
                  ((Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥S) : ↥d.G) :
                    d.ambientˣ)) *
                    deltaGGP d (Quotient.out q : ↥S) ^ (s - 1 / 2) : ℝ) : ℂ)
                else 0) *
                  torusIntegral ψ d'
                    (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥S)))
                    (Quot.out c').val s)
              ∂(probHaar (d.TorusQuot S)) :=
          Finset.sum_congr rfl fun c' _ =>
            d.descentDomain_term_eq_integral hx ψ hD.hxss hθ hω'o hω'c hω'sc hUoT hD.hUsc hD.hUfix
              hdomU hs cl c'
    _ = ((Nat.card (d.pmQuot x) : ℂ))⁻¹ * ((d.txWeylCard x U cl : ℂ))⁻¹ *
          ∫ q : d.TorusQuot S,
            ∑ c' : GammaClass d',
              ((weylCard d' c' : ℂ))⁻¹ *
                ((if ((Quotient.out q : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
                    d.IsGammaElt (Quotient.out q : ↥S) ∧ d.torusOf (Quotient.out q : ↥S) = S then
                  ((Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥S) : ↥d.G) :
                    d.ambientˣ)) *
                    deltaGGP d (Quotient.out q : ↥S) ^ (s - 1 / 2) : ℝ) : ℂ)
                else 0) *
                  torusIntegral ψ d'
                    (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥S)))
                    (Quot.out c').val s)
            ∂(probHaar (d.TorusQuot S)) := by
          rw [← Finset.mul_sum, ← integral_finsetSum _ (fun c' _ => hint_c' c')]
    _ = _ := by
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
          have hrearr : ∀ c' : GammaClass d',
              ((weylCard d' c' : ℂ))⁻¹ *
                ((if ((Quotient.out q : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
                    d.IsGammaElt (Quotient.out q : ↥S) ∧ d.torusOf (Quotient.out q : ↥S) = S then
                  ((Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥S) : ↥d.G) :
                    d.ambientˣ)) *
                    deltaGGP d (Quotient.out q : ↥S) ^ (s - 1 / 2) : ℝ) : ℂ)
                else 0) *
                  torusIntegral ψ d'
                    (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥S)))
                    (Quot.out c').val s) =
              (if ((Quotient.out q : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
                  d.IsGammaElt (Quotient.out q : ↥S) ∧ d.torusOf (Quotient.out q : ↥S) = S then
                ((Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥S) : ↥d.G) : d.ambientˣ)) *
                  deltaGGP d (Quotient.out q : ↥S) ^ (s - 1 / 2) : ℝ) : ℂ)
              else 0) * (((weylCard d' c' : ℂ))⁻¹ *
                torusIntegral ψ d'
                  (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥S)))
                  (Quot.out c').val s) := fun c' => by ring
          simp_rw [hrearr, ← Finset.mul_sum]
          congr 1
          unfold mGeomS
          exact (tsum_fintype _).symm

open Classical in
/-- Step 1 of the assembled descent identity: collapsing the fibres of `descentClassMap` rewrites
`mGeomS ψ d θ s` as a double sum over `(cl, c')` of weighted cut-off torus integrals on
`μ(T'_{c'}) ⊔ S_{cl}`. -/
private theorem mGeomS_eq_sum_txGammaClass_sum_descentDomain (ψ : NontrivialAddChar F)
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    {ω' : Set ↥(d.restrictFix x hx).G} (hω'o : IsOpen ω')
    (h1ω' : (1 : ↥(d.restrictFix x hx).G) ∈ ω')
    (hω'sc : ∀ (c : Fˣ) (g : ↥(d.restrictFix x hx).G),
      g ∈ ω' → g * (d.restrictFix x hx).diag (scalarGSpin (d.restrictFix x hx).QW c) ∈ ω')
    {U : Set ↥(GSpin d.QW)} (hUoT : IsOpen (Subtype.val ⁻¹' U : Set ↥(d.torusOf x)))
    {Ω : Set ↥d.G} (hΩc : IsClosed Ω)
    (hθ0 : ∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0)
    (hD : d.DescentDomainProps hx ω' U Ω)
    [Fintype (GammaClass (d.restrictFix x hx))]
    [Fintype (d.TxGammaClass x U)]
    {s : ℝ} (hs : 0 < s) :
    mGeomS ψ d θ s =
      ∑ cl : d.TxGammaClass x U, ∑ c' : GammaClass (d.restrictFix x hx),
        let K := (Quot.out c').val.map (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg) ⊔
          (Quot.out cl).val
        letI : MeasurableSpace (d.TorusQuot K) := borel _
        haveI : BorelSpace (d.TorusQuot K) := ⟨rfl⟩
        ((Nat.card (d.pmQuot x) * weylCard (d.restrictFix x hx) c' *
          d.txWeylCard x U cl : ℕ) : ℂ)⁻¹ *
          ∫ q' : d.TorusQuot K,
            (if ((Quotient.out q' : ↥K) : ↥(GSpin d.QW)) ∈ d.descentDomain hx ω' U then
              gammaIntegrand ψ d θ K s ((Quotient.out q' : ↥K) : ↥(GSpin d.QW)) else 0)
            ∂(probHaar (d.TorusQuot K)) := by
  let d' := d.restrictFix x hx
  let μ := GSpin.map (d.fixIsoW x) d'.nondeg
  have _ : Finite (GammaClass d) := finite_gammaClass d
  let _ : Fintype (GammaClass d) := Fintype.ofFinite _
  let Φ : GammaClass d' × d.TxGammaClass x U → GammaClass d :=
    d.descentClassMap hx hD.hxss hω'o h1ω' hD.hUfix hD.hcent
  have hΦ_mk : ∀ (T' : d'.GammaTorus) (S : d.TxGammaTorus x U)
      (hΓ : ∃ y, d.IsGammaElt y ∧ d.torusOf y = T'.val.map μ ⊔ S.val),
      Φ (Quot.mk d'.TorusConj T', Quot.mk (d.TxTorusConj x U) S) =
        Quot.mk d.TorusConj ⟨T'.val.map μ ⊔ S.val, hΓ⟩ := fun _ _ _ => rfl
  have hΦ_pm : ∀ r p, Φ (d.pmAct hx hD.hxss hD.hUpm r p) = Φ p :=
    d.descentClassMap_pmAct hx hD.hxss hω'o h1ω' hD.hUfix hD.hUpm hD.hcent
  choose gAll hgAll using fun p =>
    d.exists_conj_out_descentClassMap hx hD.hxss hω'o h1ω' hD.hUfix hD.hcent p
  let Idom : GammaClass d' × d.TxGammaClass x U → ℂ := fun p =>
    let K := (Quot.out p.1).val.map μ ⊔ (Quot.out p.2).val
    letI : MeasurableSpace (d.TorusQuot K) := borel _
    haveI : BorelSpace (d.TorusQuot K) := ⟨rfl⟩
    ((Nat.card (d.pmQuot x) * weylCard d' p.1 * d.txWeylCard x U p.2 : ℕ) : ℂ)⁻¹ *
      ∫ q' : d.TorusQuot K,
        (if ((Quotient.out q' : ↥K) : ↥(GSpin d.QW)) ∈ d.descentDomain hx ω' U then
          gammaIntegrand ψ d θ K s ((Quotient.out q' : ↥K) : ↥(GSpin d.QW)) else 0)
        ∂(probHaar (d.TorusQuot K))
  unfold mGeomS
  rw [tsum_fintype]
  have hfib : ∀ c : GammaClass d,
      ((weylCard d c : ℂ))⁻¹ * torusIntegral ψ d θ (Quot.out c).val s =
        ∑ p : {p : GammaClass d' × d.TxGammaClass x U // Φ p = c}, Idom p.val := fun c => by
    let gOf : {p : GammaClass d' × d.TxGammaClass x U // Φ p = c} → ↥(GSpin d.QW) :=
      fun p => gAll p.val
    have hgOf : ∀ p : {p : GammaClass d' × d.TxGammaClass x U // Φ p = c},
        (Quot.out p.val.1).val.map μ ⊔ (Quot.out p.val.2).val =
          (Quot.out c).val.map (MulAut.conj (gOf p)).toMonoidHom := fun p => by
      have h : (Quot.out p.val.1).val.map μ ⊔ (Quot.out p.val.2).val =
          (Quot.out (Φ p.val)).val.map (MulAut.conj (gAll p.val)).toMonoidHom := hgAll p.val
      rwa [p.property] at h
    exact d.weylCard_inv_mul_torusIntegral_eq_sum_fiber hx ψ hθ hω'o hω'sc hUoT hΩc hθ0 hD
      Φ hΦ_mk hΦ_pm c gOf hgOf hs
  simp_rw [hfib]
  have hcoll : (∑ c : GammaClass d,
        ∑ p : {p : GammaClass d' × d.TxGammaClass x U // Φ p = c}, Idom p.val) =
      ∑ p : GammaClass d' × d.TxGammaClass x U, Idom p := by
    rw [← Fintype.sum_sigma']
    exact Fintype.sum_equiv (Equiv.sigmaFiberEquiv Φ) _ _ (fun _ => rfl)
  rw [hcoll, Fintype.sum_prod_type_right]

open Classical in
/-- **Semisimple descent identity for `m_{geom,s}`** (Thesis Prop. 12.1.1(i); BP Astérisque 418,
(11.2.10)–(11.2.11); Waldspurger 2010, §§7–8): for `x ∈ GSpin(W)(F)` semisimple with `W'_x`
nondegenerate, a descent domain `(ω', U, Ω)` around `x`, `θ ∈ QC(G, χ⁻¹)` vanishing on regular
elements off `Ω`, and `s > 0`,
```
m_{geom,s}(θ) = |C_x|⁻¹ ∑'_{[S] ∈ TxGammaClass(x, U)} |W_{T_x}(S)|⁻¹
  ∫_{b ∈ S/A} 1_{b ∈ U ∩ S_♮} D^G(b)^{1/2} Δ(b)^{s − 1/2} m'_{geom,s}(θ'_b) db,
```
where `|C_x| = Nat.card (d.pmQuot x) ∈ {1, 2}` and
`θ'_b = ω'.indicator (fun g' => θ (fixEmbed g' * diag b))`. -/
theorem mGeomS_eq_sum_txGammaClass_integral (ψ : NontrivialAddChar F)
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    {ω' : Set ↥(d.restrictFix x hx).G} (hω'o : IsOpen ω') (hω'c : IsClosed ω')
    (h1ω' : (1 : ↥(d.restrictFix x hx).G) ∈ ω')
    (hω'sc : ∀ (c : Fˣ) (g : ↥(d.restrictFix x hx).G),
      g ∈ ω' → g * (d.restrictFix x hx).diag (scalarGSpin (d.restrictFix x hx).QW c) ∈ ω')
    {U : Set ↥(GSpin d.QW)} (hUoT : IsOpen (Subtype.val ⁻¹' U : Set ↥(d.torusOf x)))
    {Ω : Set ↥d.G} (hΩc : IsClosed Ω)
    (hθ0 : ∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0)
    (hD : d.DescentDomainProps hx ω' U Ω)
    (hweyl : ∀ (a : ↥(GSpin (d.restrictFix x hx).QW)) (b : ↥(GSpin d.QW)),
      b ∈ U → b ∈ d.torusOf x → (d.restrictFix x hx).diag a ∈ ω' →
      weylDisc d.lie ((d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * b) :
          ↥d.G) : d.ambientˣ) =
        weylDisc (d.restrictFix x hx).lie (((d.restrictFix x hx).diag a :
            ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) *
          weylDisc d.lie ((d.diag b : ↥d.G) : d.ambientˣ))
    {s : ℝ} (hs : 0 < s) :
    mGeomS ψ d θ s =
      ((Nat.card (d.pmQuot x) : ℂ))⁻¹ *
        ∑' cl : d.TxGammaClass x U, ((d.txWeylCard x U cl : ℂ))⁻¹ *
          letI : MeasurableSpace (d.TorusQuot (Quot.out cl).val) := borel _
          haveI : BorelSpace (d.TorusQuot (Quot.out cl).val) := ⟨rfl⟩
          ∫ q : d.TorusQuot (Quot.out cl).val,
            (if ((Quotient.out q : ↥(Quot.out cl).val) : ↥(GSpin d.QW)) ∈ U ∧
                d.IsGammaElt (Quotient.out q : ↥(Quot.out cl).val) ∧
                d.torusOf (Quotient.out q : ↥(Quot.out cl).val) = (Quot.out cl).val then
              ((Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥(Quot.out cl).val) : ↥d.G) :
                d.ambientˣ)) *
                deltaGGP d (Quotient.out q : ↥(Quot.out cl).val) ^ (s - 1 / 2) : ℝ) : ℂ)
            else 0) *
              mGeomS ψ (d.restrictFix x hx)
                (ω'.indicator fun g' =>
                  θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥(Quot.out cl).val))) s
            ∂(probHaar (d.TorusQuot (Quot.out cl).val)) := by
  have _ : Finite (GammaClass (d.restrictFix x hx)) := finite_gammaClass (d.restrictFix x hx)
  have _ : Finite (d.TxGammaClass x U) := d.finite_txGammaClass hx hD.hxss hD.hUfix
  let _ : Fintype (GammaClass (d.restrictFix x hx)) := Fintype.ofFinite _
  let _ : Fintype (d.TxGammaClass x U) := Fintype.ofFinite _
  rw [d.mGeomS_eq_sum_txGammaClass_sum_descentDomain hx ψ hθ hω'o h1ω' hω'sc hUoT hΩc hθ0 hD hs,
    tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun cl _ => ?_
  rw [d.sum_gammaClass_descentDomain_eq_integral_mGeomS hx ψ hθ hω'o hω'c hω'sc hUoT hD hweyl hs cl,
    mul_assoc]

open Classical in
/-- **Pulling out the constant factor `Δ(x)^{s−1/2}`**: when `Δ(u) = Δ(x)` on `U ∩ T_x` (supplied
by `exists_descentDomain`), the factor `Δ(x)^{s−1/2}` factors out of the entire descent sum. -/
theorem mGeomS_eq_delta_mul_sum_txGammaClass_integral (ψ : NontrivialAddChar F)
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    {ω' : Set ↥(d.restrictFix x hx).G} (hω'o : IsOpen ω') (hω'c : IsClosed ω')
    (h1ω' : (1 : ↥(d.restrictFix x hx).G) ∈ ω')
    (hω'sc : ∀ (c : Fˣ) (g : ↥(d.restrictFix x hx).G),
      g ∈ ω' → g * (d.restrictFix x hx).diag (scalarGSpin (d.restrictFix x hx).QW c) ∈ ω')
    {U : Set ↥(GSpin d.QW)} (hUoT : IsOpen (Subtype.val ⁻¹' U : Set ↥(d.torusOf x)))
    {Ω : Set ↥d.G} (hΩc : IsClosed Ω)
    (hθ0 : ∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0)
    (hD : d.DescentDomainProps hx ω' U Ω)
    (hUdelta : ∀ u ∈ U, u ∈ d.torusOf x → deltaGGP d u = deltaGGP d x)
    (hweyl : ∀ (a : ↥(GSpin (d.restrictFix x hx).QW)) (b : ↥(GSpin d.QW)),
      b ∈ U → b ∈ d.torusOf x → (d.restrictFix x hx).diag a ∈ ω' →
      weylDisc d.lie ((d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg a * b) :
          ↥d.G) : d.ambientˣ) =
        weylDisc (d.restrictFix x hx).lie (((d.restrictFix x hx).diag a :
            ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) *
          weylDisc d.lie ((d.diag b : ↥d.G) : d.ambientˣ))
    {s : ℝ} (hs : 0 < s) :
    mGeomS ψ d θ s =
      ((Nat.card (d.pmQuot x) : ℂ))⁻¹ * ((deltaGGP d x ^ (s - 1 / 2) : ℝ) : ℂ) *
        ∑' cl : d.TxGammaClass x U, ((d.txWeylCard x U cl : ℂ))⁻¹ *
          letI : MeasurableSpace (d.TorusQuot (Quot.out cl).val) := borel _
          haveI : BorelSpace (d.TorusQuot (Quot.out cl).val) := ⟨rfl⟩
          ∫ q : d.TorusQuot (Quot.out cl).val,
            (if ((Quotient.out q : ↥(Quot.out cl).val) : ↥(GSpin d.QW)) ∈ U ∧
                d.IsGammaElt (Quotient.out q : ↥(Quot.out cl).val) ∧
                d.torusOf (Quotient.out q : ↥(Quot.out cl).val) = (Quot.out cl).val then
              (Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥(Quot.out cl).val) : ↥d.G) :
                d.ambientˣ)) : ℂ)
            else 0) *
              mGeomS ψ (d.restrictFix x hx)
                (ω'.indicator fun g' =>
                  θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥(Quot.out cl).val))) s
            ∂(probHaar (d.TorusQuot (Quot.out cl).val)) := by
  classical
  rw [d.mGeomS_eq_sum_txGammaClass_integral hx ψ hθ hω'o hω'c h1ω' hω'sc hUoT hΩc hθ0 hD hweyl hs]
  have _ : Finite (d.TxGammaClass x U) := d.finite_txGammaClass hx hD.hxss hD.hUfix
  let _ : Fintype (d.TxGammaClass x U) := Fintype.ofFinite _
  rw [mul_assoc]
  refine congrArg (((Nat.card (d.pmQuot x) : ℂ))⁻¹ * ·) ?_
  rw [tsum_fintype, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun cl _ => ?_
  let S := (Quot.out cl).val
  let _ : MeasurableSpace (d.TorusQuot S) := borel _
  have _ : BorelSpace (d.TorusQuot S) := ⟨rfl⟩
  have hpull : ∀ q : d.TorusQuot S,
      (if ((Quotient.out q : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
          d.IsGammaElt (Quotient.out q : ↥S) ∧ d.torusOf (Quotient.out q : ↥S) = S then
        ((Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥S) : ↥d.G) : d.ambientˣ)) *
          deltaGGP d (Quotient.out q : ↥S) ^ (s - 1 / 2) : ℝ) : ℂ) else 0) *
        mGeomS ψ (d.restrictFix x hx)
          (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥S))) s =
      ((deltaGGP d x ^ (s - 1 / 2) : ℝ) : ℂ) *
        ((if ((Quotient.out q : ↥S) : ↥(GSpin d.QW)) ∈ U ∧
            d.IsGammaElt (Quotient.out q : ↥S) ∧ d.torusOf (Quotient.out q : ↥S) = S then
          (Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥S) : ↥d.G) : d.ambientˣ)) : ℂ)
        else 0) *
          mGeomS ψ (d.restrictFix x hx)
            (ω'.indicator fun g' => θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥S))) s) := by
    intro q
    split_ifs with hq
    · rw [hUdelta _ hq.1 ((Quot.out cl).property.1 (Quotient.out q).property),
        Complex.ofReal_mul]
      ring
    · simp
  have hint_eq := integral_congr_ae (μ := probHaar (d.TorusQuot S))
    (Filter.Eventually.of_forall hpull)
  rw [integral_const_mul] at hint_eq
  change ((d.txWeylCard x U cl : ℂ))⁻¹ * _ =
    ((deltaGGP d x ^ (s - 1 / 2) : ℝ) : ℂ) * (((d.txWeylCard x U cl : ℂ))⁻¹ * _)
  rw [hint_eq]
  ring

end GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] in
/-- An `IsInvariantClopen` subset of `G'(F)` is stable under right multiplication by
`d'.diag (scalarGSpin d'.QW c)`. -/
theorem IsInvariantClopen.mul_diag_scalarGSpin {d' : GGPData F} {ω' : Set ↥d'.G}
    (hω' : IsInvariantClopen d' ω') (c : Fˣ) (g : ↥d'.G) (hg : g ∈ ω') :
    g * d'.diag (scalarGSpin d'.QW c) ∈ ω' := by
  have hmem : d'.diag (scalarGSpin d'.QW c) ∈ d'.AG := d'.AGH_le_AG ⟨c, rfl⟩
  have hcomm : g * d'.diag (scalarGSpin d'.QW c) = d'.diag (scalarGSpin d'.QW c) * g :=
    Subgroup.mem_center_iff.mp (d'.AG_le_center hmem) g
  rw [hcomm]
  exact hω'.2.2.2 ⟨_, hmem⟩ g hg

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

open Classical in
/-- **Direct wrapper for `exists_descentDomain`**: given any `(ω', U, Ω)` satisfying the clauses
of `exists_descentDomain`, every `θ ∈ QC(G, χ⁻¹)` vanishing on regular elements off `Ω` obeys the
semisimple descent identity for `m_{geom,s}` at every `s > 0` (Thesis (12.1.7); BP Astérisque
418, (11.2.11)), with constant `|C_x|⁻¹ ∈ {1, 1/2}` and `Δ(x)^{s−1/2}` factored out.  The printed
(12.1.7) has no factor `|C_x|⁻¹`, `C_x = N^±(x)/Z(x)`: it accounts for the elements of
`GSpin(W)(F)` conjugating `x` to `−x`, and is `1` when there is none. -/
theorem mGeomS_descent_of_exists_descentDomain (ψ : NontrivialAddChar F)
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    {ω' : Set ↥(d.restrictFix x hx).G} {U : Set ↥(GSpin d.QW)} {Ω : Set ↥d.G}
    (hω' : IsInvariantClopen (d.restrictFix x hx) ω')
    (h1ω' : (1 : ↥(d.restrictFix x hx).G) ∈ ω')
    (hUoT : IsOpen (Subtype.val ⁻¹' U : Set ↥(d.torusOf x)))
    (hUsc : ∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U)
    (hUpm : ∀ g : ↥(GSpin d.QW),
      (g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin d.QW (-1)) →
      ∀ u ∈ U, g * u * g⁻¹ ∈ U)
    (hΩc : IsClosed Ω)
    (hθ0 : ∀ g ∈ regularSet d.G d.lie, g ∉ Ω → θ g = 0)
    (hUfix : ∀ u ∈ U, u ∈ d.torusOf x → fixedSub u = fixedSub x ∧ deltaGGP d u = deltaGGP d x)
    (hcov : ∀ t : ↥(GSpin d.QW), d.diag t ∈ Ω →
      ∃ (g : ↥(GSpin d.QW)) (c : Fˣ) (y' : ↥(GSpin (d.restrictFix x hx).QW))
        (u : ↥(GSpin d.QW)), u ∈ U ∧ u ∈ d.torusOf x ∧ (d.restrictFix x hx).diag y' ∈ ω' ∧
        g * t * g⁻¹ = GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u *
          scalarGSpin d.QW c)
    (hrig : ∀ (y'₁ y'₂ : ↥(GSpin (d.restrictFix x hx).QW)) (u₁ u₂ : ↥(GSpin d.QW)),
      u₁ ∈ U → u₁ ∈ d.torusOf x → (d.restrictFix x hx).diag y'₁ ∈ ω' →
      u₂ ∈ U → u₂ ∈ d.torusOf x → (d.restrictFix x hx).diag y'₂ ∈ ω' →
      ∀ (g : ↥(GSpin d.QW)) (c : Fˣ),
        g * (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₁ * u₁) * g⁻¹ =
          GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₂ * u₂ * scalarGSpin d.QW c →
        g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin d.QW (-1))
    (htw : ∀ g : ↥(GSpin d.QW),
      (g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x * scalarGSpin d.QW (-1)) →
      ∀ y'₁ y'₂ : ↥(GSpin (d.restrictFix x hx).QW),
        g * GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₁ * g⁻¹ =
          GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y'₂ →
        (d.restrictFix x hx).diag y'₁ ∈ ω' → (d.restrictFix x hx).diag y'₂ ∈ ω')
    (htr : ∀ (y' : ↥(GSpin (d.restrictFix x hx).QW)) (u : ↥(GSpin d.QW)),
      u ∈ U → u ∈ d.torusOf x → (d.restrictFix x hx).diag y' ∈ ω' →
      (∀ g : ↥d.G,
        g * d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) =
          d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) * g →
        g * d.diag x = d.diag x * g) ∧
      weylDisc d.lie ((d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) :
          ↥d.G) : d.ambientˣ) =
        weylDisc (d.restrictFix x hx).lie (((d.restrictFix x hx).diag y' :
            ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) *
          weylDisc d.lie ((d.diag u : ↥d.G) : d.ambientˣ))
    {s : ℝ} (hs : 0 < s) :
    mGeomS ψ d θ s =
      ((Nat.card (d.pmQuot x) : ℂ))⁻¹ * ((deltaGGP d x ^ (s - 1 / 2) : ℝ) : ℂ) *
        ∑' cl : d.TxGammaClass x U, ((d.txWeylCard x U cl : ℂ))⁻¹ *
          letI : MeasurableSpace (d.TorusQuot (Quot.out cl).val) := borel _
          haveI : BorelSpace (d.TorusQuot (Quot.out cl).val) := ⟨rfl⟩
          ∫ q : d.TorusQuot (Quot.out cl).val,
            (if ((Quotient.out q : ↥(Quot.out cl).val) : ↥(GSpin d.QW)) ∈ U ∧
                d.IsGammaElt (Quotient.out q : ↥(Quot.out cl).val) ∧
                d.torusOf (Quotient.out q : ↥(Quot.out cl).val) = (Quot.out cl).val then
              (Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥(Quot.out cl).val) : ↥d.G) :
                d.ambientˣ)) : ℂ)
            else 0) *
              mGeomS ψ (d.restrictFix x hx)
                (ω'.indicator fun g' =>
                  θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥(Quot.out cl).val))) s
            ∂(probHaar (d.TorusQuot (Quot.out cl).val)) := by
  have hD : d.DescentDomainProps hx ω' U Ω :=
    { hxss := hxss
      hUsc := hUsc
      hUpm := fun g hg => hUpm g hg
      hUfix := fun u huU huT => (hUfix u huU huT).1
      htw := fun g hg => htw g hg
      hrig := fun y'₁ y'₂ u₁ u₂ hu₁U hu₁T hy'₁ hu₂U hu₂T hy'₂ g c heq =>
        hrig y'₁ y'₂ u₁ u₂ hu₁U hu₁T hy'₁ hu₂U hu₂T hy'₂ g c heq
      hcov := hcov
      hcent := fun y' u huU huT hy'ω => (htr y' u huU huT hy'ω).1 }
  exact d.mGeomS_eq_delta_mul_sum_txGammaClass_integral hx ψ hθ hω'.1 hω'.2.1 h1ω'
    hω'.mul_diag_scalarGSpin hUoT hΩc hθ0 hD
    (fun u huU huT => (hUfix u huU huT).2)
    (fun a b hbU hbT haω => (htr a b hbU hbT haω).2) hs

end GGPData

end GSpinGGP
