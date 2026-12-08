/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.FixCentralizerJHat
import GSpinGGP.TraceFormula.DescentQC
import GSpinGGP.TraceFormula.MeasTorusConj
import GSpinGGP.TraceFormula.TorusSliceExp
import GSpinGGP.TraceFormula.MGeomDescent
import GSpinGGP.TraceFormula.RegularSetAG
import GSpinGGP.TraceFormula.InvariantSets
import GSpinGGP.TraceFormula.LieTorusScale
import GSpinGGP.Foundations.EvaluationBasis
import GSpinGGP.Foundations.ExpLocal

/-!
# The descended quasi-characters near a point: a finite decomposition

Let `x ∈ GSpin(W)(F)` be semisimple with `W'_x` nondegenerate, `d' = d.restrictFix x hx`,
`ι = fixEmbed`, `θ ∈ QC(G(F), χ⁻¹)`, `ω' ⊆ G'_x(F)` an invariant clopen set and `U ⊆ GSpin(W)(F)`
with `G_{ι(g') diag u} ⊆ G_x` for `g' ∈ ω'`, `u ∈ U ∩ T_x`. Fix a `Γ`-torus `S ≤ T_x`, a semisimple
`h' ∈ ω'` and `b₀ ∈ U ∩ S` (not necessarily regular in `S`). Near `(h', b₀)` the functions
`g' ↦ θ(ι(g') diag b)`, `b ∈ U ∩ S_♮` near `b₀` modulo `F^×`, lie in a finite-dimensional space:
at `g₀ = ι(h') diag b₀`, with `g' = a · k (h' e^{Y'}) k⁻¹` and `b = b₀ e^{Y} c`,

  `θ(ι(g') diag b) = χ'(a)⁻¹ ∑_O c_O ĵ^{𝔪₁}(O₁, Φ Y') ĵ^{𝔪₂}(O₂, diag Y)`

(local expansion of `θ` at `g₀` and the product formula `jHat_fixAmb_product`), and the first
factor does not depend on `b`. Choosing a basis among the functions and evaluation points for the
coordinates (`exists_eval_basis_of_mem_span`) gives `exists_local_finite_span_fixEmbed_mul`.
(Thesis Prop 12.1.1(i), proof of (12.1.6); Beuzart-Plessis, Astérisque 418, proof of Prop 11.2.1,
(11.2.10).)

* `exists_nhds_isRegularSS_lieCentralizer_of_mul_expA`: for `g` semisimple and `Y ∈ 𝔤_g` small,
  `g e^Y` regular in `G` forces `Y` regular in `𝔤_g`.
* `exists_isInvariantClopen_forall_eq_AG_mul_conj_mul_expA`: an invariant clopen neighbourhood of a
  semisimple `g` made of the `a · k (g e^Y) k⁻¹`, `a ∈ A_G(F)`, `Y ∈ 𝔤_g` small
  (`waldspurger_goodNbhd`, `isInvariantClopen_AG_mul`).
* `exists_open_nhds_torusQuot_expA`: near `q₀ ∈ S(F)/A(F)`, every `out q` is
  `out q₀ · t · c` with `t = e^Y ∈ S(F)`, `Y ∈ 𝔰 = Lie(S)` small and `c ∈ F^×`.
* `diagLie_mem_lieOrthFixAmb`: such `diag Y` lie in the second summand `𝔪₂` at `ι(h') diag b₀`.
* `exists_local_finite_span_fixEmbed_mul`: the finite decomposition.
-/

noncomputable section

open CliffordAlgebra Filter Topology
open scoped Pointwise

namespace GSpinGGP

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 1. Regularity near a semisimple point -/

/-- **Regularity of `g e^Y` in `G` gives regularity of `Y` in `𝔤_g`**, for `g` semisimple and
`Y ∈ 𝔤_g` near `0`: `e^Y = g⁻¹ (g e^Y)` is a product of commuting semisimple elements, hence
semisimple, so `Y` is (`exists_nhds_isSS_of_isSS_expA`); and `(𝔤_g)_Y ⊆ 𝔤_{g e^Y}` is abelian. -/
theorem exists_nhds_isRegularSS_lieCentralizer_of_mul_expA (d : GGPData F) (g : ↥d.G)
    (hss : IsSS F ((g : d.ambientˣ) : d.ambient)) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ Y ∈ ω₀,
      Y ∈ lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient) →
      ∀ g' : ↥d.G, ((g' : d.ambientˣ) : d.ambient) = ((g : d.ambientˣ) : d.ambient) * expA F Y →
        g' ∈ regularSet d.G d.lie →
        IsRegularSS (lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient)) Y := by
  obtain ⟨ω₀, hω₀, hss₀⟩ := exists_nhds_isSS_of_isSS_expA F (A := d.ambient)
  refine ⟨ω₀, hω₀, fun Y hYω hYc g' hg' hreg => ?_⟩
  obtain ⟨-, hgY⟩ := mem_lieCentralizer.mp hYc
  have hgeY : Commute ((g : d.ambientˣ) : d.ambient) (expA F Y) :=
    commute_expA_of_commute hgY
  -- `e^Y = g⁻¹ · g'` is semisimple
  have heY : IsSS F (expA F Y) := by
    have hc : Commute (((g : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient)
        (((g : d.ambientˣ) : d.ambient) * expA F Y) :=
      ((Commute.refl _).mul_right hgeY).units_inv_left
    have := isSS_mul_of_commute hc (isSS_coe_inv hss) (hg' ▸ hreg.1)
    rwa [← mul_assoc, Units.inv_mul, one_mul] at this
  refine ⟨hss₀ Y hYω heY, ?_⟩
  -- `(𝔤_g)_Y ⊆ 𝔤_{g'}`, which is abelian
  have hsub : ∀ Z ∈ lieCentralizer (lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient)) Y,
      Z ∈ lieCentralizer d.lie ((g' : d.ambientˣ) : d.ambient) := by
    intro Z hZ
    obtain ⟨hZg, hZY⟩ := mem_lieCentralizer.mp hZ
    obtain ⟨hZl, hgZ⟩ := mem_lieCentralizer.mp hZg
    have hcz : Commute Z (expA F Y) := commute_expA_of_commute (Commute.symm hZY)
    refine mem_lieCentralizer.mpr ⟨hZl, ?_⟩
    rw [hg', mul_assoc, ← hcz.eq, ← mul_assoc, hgZ, mul_assoc]
  refine ⟨fun a b => Subtype.ext ?_⟩
  have := congrArg Subtype.val
    (hreg.2.trivial (⟨a, hsub a a.property⟩ : ↥(lieCentralizer d.lie _)) ⟨b, hsub b b.property⟩)
  exact this

/-! ## 2. Invariant clopen neighbourhoods of a semisimple point -/

/-- **An invariant clopen neighbourhood of a semisimple `x` made of the `a · k (x e^Y) k⁻¹`**,
`a ∈ A_G(F)`, `k ∈ G(F)`, `Y ∈ ω₀ ∩ 𝔤_x` (`waldspurger_goodNbhd`: its `G`-domain `Ω ∋ x` is
compact modulo conjugation, so `A_G(F) · Ω` is an invariant clopen set,
`isInvariantClopen_AG_mul`). -/
theorem exists_isInvariantClopen_forall_eq_AG_mul_conj_mul_expA (d : GGPData F) (x : ↥d.G)
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) {ω₀ : Set d.ambient}
    (hω₀ : ω₀ ∈ 𝓝 (0 : d.ambient)) :
    ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ x ∈ Ω ∧ ∀ r ∈ Ω, ∃ a : ↥d.G, a ∈ d.AG ∧
      ∃ k z : ↥d.G, z * x = x * z ∧ r = a * (k * (x * z) * k⁻¹) ∧
        ∃ Y ∈ ω₀, Y ∈ lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient) ∧
          ((z : d.ambientˣ) : d.ambient) = expA F Y := by
  obtain ⟨ω, E, Ω, hωlie, h0, -, -, -, -, hEc, -, -, ⟨e, he⟩, hΩo, hΩc, hΩinv, hΩeq,
    ⟨K, hK, hKsub⟩, hsmall⟩ := waldspurger_goodNbhd d x hx hω₀
  have h1E : (1 : ↥d.G) ∈ E := by
    have hv := he ⟨0, h0⟩
    rw [expA_zero_eq_one] at hv
    have h1 : ((e ⟨0, h0⟩ : ↥E) : ↥d.G) = 1 := Subtype.ext (Units.ext hv)
    exact h1 ▸ (e ⟨0, h0⟩).property
  have hxΩ : x ∈ Ω := by rw [hΩeq]; exact ⟨1, 1, h1E, by group⟩
  refine ⟨(d.AG : Set ↥d.G) * Ω, d.isInvariantClopen_AG_mul hΩo hΩc hΩinv hK hKsub,
    ⟨1, d.AG.one_mem, x, hxΩ, one_mul x⟩, fun r hr => ?_⟩
  obtain ⟨a, ha, w, hw, rfl⟩ := hr
  rw [hΩeq] at hw
  obtain ⟨y, z', hz'E, rfl⟩ := hw
  obtain ⟨X, hX⟩ := e.surjective ⟨z', hz'E⟩
  have hz'X : ((z' : d.ambientˣ) : d.ambient) = expA F (X : d.ambient) := by rw [← he X, hX]
  obtain ⟨h, hhx, Y, hY, hXeq⟩ := hsmall X X.property
  have hz'x : z' * x = x * z' := hEc z' hz'E
  have hxh : h * x * h⁻¹ = x := by rw [hhx, mul_assoc, mul_inv_cancel, mul_one]
  have hhx' : h⁻¹ * x = x * h⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hxh]
  refine ⟨a, ha, y * h, h⁻¹ * z' * h, ?_, ?_, Y, hY, ?_, ?_⟩
  · calc h⁻¹ * z' * h * x = h⁻¹ * z' * x * h := by rw [mul_assoc (h⁻¹ * z'), hhx, ← mul_assoc]
      _ = h⁻¹ * x * z' * h := by rw [mul_assoc h⁻¹, hz'x, ← mul_assoc]
      _ = x * h⁻¹ * z' * h := by rw [hhx']
      _ = x * (h⁻¹ * z' * h) := by simp only [mul_assoc]
  · congr 1
    calc y * (x * z') * y⁻¹ = y * (h * x * h⁻¹ * z') * y⁻¹ := by rw [hxh]
      _ = y * h * (x * (h⁻¹ * z' * h)) * (y * h)⁻¹ := by group
  · have hmem : ((h⁻¹ : ↥d.G) : d.ambientˣ) ∈ grpCentralizer d.G ((x : d.ambientˣ)) :=
      Subgroup.mem_inf.mpr ⟨(h⁻¹).property, Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg (fun k : ↥d.G => (k : d.ambientˣ)) hhx')⟩
    have := conj_mem_lieCentralizer (fun k hk Z hZ => d.conj_mem_lie ⟨k, hk⟩ hZ) hmem
      (hωlie X.property)
    rwa [hXeq, show (((h⁻¹ : ↥d.G) : d.ambientˣ) : d.ambient) *
        ((((h : ↥d.G) : d.ambientˣ) : d.ambient) * Y *
          ((((h : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient)) *
        ((((h⁻¹ : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) = Y by
      simp only [InvMemClass.coe_inv, inv_inv, ← mul_assoc, Units.inv_mul, one_mul]
      rw [mul_assoc, Units.inv_mul, mul_one]] at this
  · have hv : (((h⁻¹ * z' * h : ↥d.G) : d.ambientˣ) : d.ambient) =
        ((((h : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) *
          (((z' : ↥d.G) : d.ambientˣ) : d.ambient) * (((h : ↥d.G) : d.ambientˣ) : d.ambient) := by
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Units.val_mul]
    rw [hv, hz'X, hXeq, expA_units_conj]
    simp only [← mul_assoc, Units.inv_mul, one_mul]
    rw [mul_assoc, Units.inv_mul, mul_one]

/-! ## 3. A chart of `S(F)/A(F)` near a point -/

/-- The scalar trace vanishes on `so(V)` (its elements have traceless left multiplication,
`scalarTrace_eq_inv_two_pow_mul_trace_mulLeft`). -/
theorem scalarTrace_eq_zero_of_mem_soSub {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] {Q : QuadraticForm F V} {X : CliffordAlgebra Q} (hX : X ∈ soSub Q) :
    scalarTrace Q X = 0 := by
  rw [scalarTrace_eq_inv_two_pow_mul_trace_mulLeft]
  have h : LinearMap.trace F _ (LinearMap.mulLeft F X) = 0 := hX.2
  rw [h, mul_zero]

/-- **A chart of `S(F)/A(F)` near `q₀`**, for a `Γ`-torus `S`: for `ω₂ ∈ 𝓝 0` there is an open
`V ∋ q₀` such that for `q ∈ V`, `out q = out q₀ · t · c` with `c ∈ F^×`, `t ∈ S(F)`, `t = e^Y` and
`Y ∈ ω₂ ∩ 𝔰`, `𝔰 = Lie(S)` (`lieTorus`). Near `1`, `s ∈ S(F)` is `e^W` (`exists_logA`) with
`W − τ(W) ∈ 𝔰` (`exists_nhds_exists_conj_sub_mem_lieTorus`, `τ` the scalar trace), and
`e^W = e^{τ(W)} e^{W − τ(W)}` with `e^{τ(W)} ∈ F^×`. -/
theorem exists_open_nhds_torusQuot_expA (d : GGPData F) {x : ↥(GSpin d.QW)}
    {U : Set ↥(GSpin d.QW)} (S : d.TxGammaTorus x U) (q₀ : d.TorusQuot S.val)
    {ω₂ : Set (CliffordAlgebra d.QW)} (hω₂ : ω₂ ∈ 𝓝 (0 : CliffordAlgebra d.QW)) :
    ∃ V : Set (d.TorusQuot S.val), IsOpen V ∧ q₀ ∈ V ∧ ∀ q ∈ V,
      ∃ (c : Fˣ) (t : ↥(GSpin d.QW)) (Y : CliffordAlgebra d.QW), t ∈ S.val ∧
        Y ∈ d.lieTorus S.val ∧ Y ∈ ω₂ ∧
        ((t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F Y ∧
        ((Quotient.out q : ↥S.val) : ↥(GSpin d.QW)) =
          (Quotient.out q₀ : ↥S.val) * t * scalarGSpin d.QW c := by
  obtain ⟨-, u₀, -, hu₀Γ, hu₀S⟩ := S.property
  obtain ⟨log, hlogc, hlog1, hlogexp⟩ := exists_logA F (A := CliffordAlgebra d.QW)
  obtain ⟨U₁, hU₁, h₁⟩ := d.exists_nhds_exists_conj_sub_mem_lieTorus
  obtain ⟨U₃, hU₃, h₃⟩ := d.exists_nhds_exists_mem_torusOf_eq_expA_conj
  obtain ⟨Ua, hUa, hadd⟩ := expA_add_of_commute F (A := CliffordAlgebra d.QW)
  -- the scalar part and the traceless part
  set σ : (CliffordAlgebra d.QW) →ₗ[F] (CliffordAlgebra d.QW) :=
    (Algebra.linearMap F (CliffordAlgebra d.QW)).comp (scalarTrace d.QW)
  set π : (CliffordAlgebra d.QW) →ₗ[F] (CliffordAlgebra d.QW) := LinearMap.id - σ
  have hσc : Continuous σ := IsModuleTopology.continuous_of_linearMap σ
  have hπc : Continuous π := IsModuleTopology.continuous_of_linearMap π
  have hWn : U₁ ∩ π ⁻¹' (ω₂ ∩ U₃ ∩ Ua) ∩ σ ⁻¹' Ua ∈ 𝓝 (0 : (CliffordAlgebra d.QW)) := by
    refine inter_mem (inter_mem hU₁ ?_) ?_
    · exact hπc.continuousAt.preimage_mem_nhds (by
        rw [map_zero]; exact inter_mem (inter_mem hω₂ hU₃) hUa)
    · exact hσc.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hUa)
  set Wn := U₁ ∩ π ⁻¹' (ω₂ ∩ U₃ ∩ Ua) ∩ σ ⁻¹' Ua
  -- a neighbourhood of `1` in `S(F)` on which `log` inverts `exp` and lands in `Wn`
  set cv : ↥S.val → CliffordAlgebra d.QW := fun s =>
    (((s : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
  have hcv : Continuous cv :=
    Units.continuous_val.comp (continuous_subtypeVal.comp continuous_subtypeVal)
  have hcv1 : cv 1 = 1 := rfl
  have hN : cv ⁻¹' (log ⁻¹' Wn ∩ {u | expA F (log u) = u}) ∈ 𝓝 (1 : ↥S.val) := by
    refine hcv.continuousAt.preimage_mem_nhds ?_
    rw [hcv1]
    exact inter_mem (hlogc.preimage_mem_nhds (by rw [hlog1]; exact hWn)) hlogexp
  obtain ⟨N₀, hN₀N, hN₀o, h1N₀⟩ := mem_nhds_iff.mp hN
  set b₀ : ↥S.val := Quotient.out q₀
  refine ⟨QuotientGroup.mk '' ((fun s => b₀⁻¹ * s) ⁻¹' N₀), QuotientGroup.isOpenMap_coe _
    (hN₀o.preimage (continuous_const.mul continuous_id)),
    ⟨b₀, by simpa using h1N₀, QuotientGroup.out_eq' q₀⟩,
    ?_⟩
  rintro q ⟨s, hs, rfl⟩
  obtain ⟨⟨a, ha⟩, hq⟩ := QuotientGroup.mk_out_eq_mul (d.scalarsIn S.val) s
  obtain ⟨c, hc⟩ := (Subgroup.mem_subgroupOf).mp ha
  set n : ↥S.val := b₀⁻¹ * s
  obtain ⟨hnW, hnexp⟩ := hN₀N hs
  set W := log (cv n)
  have hnT : (n : ↥(GSpin d.QW)) ∈ d.torusOf u₀ := by rw [hu₀S]; exact n.property
  obtain ⟨c', hc'⟩ := h₁ u₀ hu₀Γ 1 W hnW.1.1 ⟨n, hnT⟩ (by simpa using hnexp.symm)
  replace hc' : W - algebraMap F (CliffordAlgebra d.QW) c' ∈ d.lieTorus (d.torusOf u₀) := by
    simpa using hc'
  have hc'tr : c' = scalarTrace d.QW W := by
    have h0 := scalarTrace_eq_zero_of_mem_soSub hc'.1
    rw [map_sub, scalarTrace_algebraMap, sub_eq_zero] at h0
    exact h0.symm
  set Y := W - algebraMap F (CliffordAlgebra d.QW) c'
  have hYπ : π W = Y := by simp [π, σ, Y, hc'tr]
  have hYW : Y ∈ ω₂ ∩ U₃ ∩ Ua := hYπ ▸ hnW.1.2
  obtain ⟨t, ht⟩ := h₃ u₀ 1 Y hYW.1.2 (by simpa using hc')
  replace ht : (((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      expA F Y := by simpa using ht
  -- `e^W = e^{c'} e^Y` with `e^{c'} ∈ F`
  have hσW : algebraMap F (CliffordAlgebra d.QW) c' ∈ Ua := by
    have := hnW.2; simpa [σ, hc'tr] using this
  have hWsplit : expA F W = expA F (algebraMap F (CliffordAlgebra d.QW) c') * expA F Y := by
    rw [← hadd _ hσW _ hYW.2 (Algebra.commutes c' Y)]
    congr 1; simp [Y]
  obtain ⟨e, he⟩ : expA F (algebraMap F (CliffordAlgebra d.QW) c') ∈
      Set.range (algebraMap F (CliffordAlgebra d.QW)) :=
    Algebra.mem_bot.mp (expA_mem_subalgebra ⊥ (Subalgebra.algebraMap_mem _ c'))
  have hn' : cv n = algebraMap F (CliffordAlgebra d.QW) e * expA F Y := by rw [← hnexp, hWsplit, he]
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hn'
    exact (((n : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)).ne_zero hn'
  have hnt : (n : ↥(GSpin d.QW)) = (t : ↥(GSpin d.QW)) * scalarGSpin d.QW (Units.mk0 e he0) := by
    refine Subtype.ext (Units.ext ?_)
    change cv n = _
    rw [hn', Subgroup.coe_mul, Units.val_mul, ← ht]
    simp [scalarGSpin, Algebra.commutes]
  refine ⟨Units.mk0 e he0 * c, t, Y, by rw [← hu₀S]; exact t.property,
    by rw [← hu₀S]; exact hc', hYW.1.1, ht, ?_⟩
  have hs : s = b₀ * n := by simp [n]
  rw [hq, Subgroup.coe_mul, hs, Subgroup.coe_mul, hnt, map_mul]
  have ha' : ((⟨a, ha⟩ : ↥(d.scalarsIn S.val)) : ↥S.val) = a := rfl
  rw [ha', ← hc]
  group

/-! ## 4. The second summand at `ι(h') diag b₀` -/

variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

local notation "d'" => d.restrictFix x hx

set_option quotPrecheck false in
local notation "Φ" =>
  (CliffordAlgebra.map (GGPData.fixIsoW _ x)).prodMap (CliffordAlgebra.map (GGPData.fixIsoV _ hx))

/-- **`diag Y ∈ 𝔪₂` for `Y ∈ Lie(S)`** (`S ∋ b₀`) commuting with the image of `Φ`: `diag Y`
commutes with `ι(h')` and `diag b₀`, so lies in `𝔤_{ι(h') diag b₀}`, and it is orthogonal to
`Φ(𝔤'_{h'})` since both its components have scalar trace `0` (`bilin_fixAmb_of_commute`). -/
theorem diagLie_mem_lieOrthFixAmb (h' : ↥(d').G) {S : Subgroup ↥(GSpin d.QW)} {b₀ : ↥(GSpin d.QW)}
    (hb₀ : b₀ ∈ S) {Y : CliffordAlgebra d.QW} (hY : Y ∈ d.lieTorus S)
    (hYΦ : ∀ b, Commute (d.diagLie Y) (Φ b)) :
    d.diagLie Y ∈ d.lieOrthFixAmb hx h' b₀ := by
  have hYl : d.diagLie Y ∈ d.lie := d.lieZero_le_lie (d.diagLie_mem_lieZero hY.1)
  refine ⟨⟨mem_lieCentralizer.mpr ⟨hYl, ?_⟩, fun m hm => ?_⟩, ?_⟩
  · have hb : Commute (((b₀ : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW) Y := hY.2.1 b₀ hb₀
    have hval : (((d.fixEmbed hx h' * d.diag b₀ : ↥d.G) : d.ambientˣ) : d.ambient) =
        Φ (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient) *
          d.diagLie (((b₀ : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW) := by
      rw [Subgroup.coe_mul, Units.val_mul, d.coe_diag_eq_diagLie]; rfl
    rw [hval]
    exact (((hYΦ _).symm.mul_left (d.commute_diagLie hb)).eq)
  · obtain ⟨Y', -, rfl⟩ := (d.mem_lieMapFixAmb hx h').mp hm
    change d.bilin (Φ Y') (d.diagLie Y) = 0
    rw [ggp_bilin_symm, d.bilin_fixAmb_of_commute hx hYl hYΦ]
    have h1 : scalarTrace d.QW (d.diagLie Y).1 = 0 := scalarTrace_eq_zero_of_mem_soSub hY.1
    have h2 : scalarTrace d.QV (d.diagLie Y).2 = 0 :=
      scalarTrace_eq_zero_of_mem_soSub (map_mem_soSub d.nondeg _ hY.1)
    rw [h1, h2, map_zero, map_zero, Prod.mk_zero_zero, map_zero, LinearMap.zero_apply,
      mul_zero]
  · change d.diagLie Y ∈ Subalgebra.centralizer F (Set.range Φ)
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨b, rfl⟩
    exact (hYΦ b).symm.eq

/-! ## 5. The finite decomposition near `(h', b₀)` -/

/-- **One value of a descended function near `(h', b₀)`**: with `g₀ = ι(h') diag b₀`,
`g' = a · k (h' z) k⁻¹` (`a ∈ A_{G'_x}(F)`, `z = e^{Y'}`, `Y' ∈ 𝔤'_{h'}`) and `b = b₀ t c`
(`t = e^{Y}`, `Y ∈ Lie(S)`, `c ∈ F^×`), `θ(ι(g') diag b) = χ'(a)⁻¹ θ(ι(h' z) diag (b₀ t))`
(`mul_fixEmbed_of_mem_QC`, invariance of `θ` under `ι(k)`, `descended_mul_scalar`), and
`ι(h' z) diag (b₀ t) = g₀ e^{Φ Y' + diag Y}`. -/
theorem descended_eq_of_eq_conj_mul_expA (hW' : ¬ IsHypPlane (d').QW)
    (hV' : ¬ IsHypPlane (d').QV) {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    (ψ : NontrivialAddChar F) {ω' : Set ↥(d').G} (hω' : IsInvariantClopen (d') ω')
    {h' g' a k z : ↥(d').G} (ha : a ∈ (d').AG) (hg' : g' = a * (k * (h' * z) * k⁻¹))
    (hg'ω : g' ∈ ω') (hg'reg : g' ∈ regularSet (d').G (d').lie)
    {b b₀ t : ↥(GSpin d.QW)} {c : Fˣ} (hb : b = b₀ * t * scalarGSpin d.QW c)
    (hbT : b ∈ d.torusOf x) (hbfix : fixedSub b = fixedSub x) (hbΓ : d.IsGammaElt b)
    (hcent : ∀ g'' ∈ ω', ∀ g : ↥d.G,
      g * (d.fixEmbed hx g'' * d.diag b) = (d.fixEmbed hx g'' * d.diag b) * g →
      g * d.diag x = d.diag x * g) :
    θ (d.fixEmbed hx g' * d.diag b) =
        ((((χ.restrictFix hx hW' hV').toHom ⟨a, ha⟩)⁻¹ : Circle) : ℂ) *
          θ (d.fixEmbed hx (h' * z) * d.diag (b₀ * t)) ∧
      d.fixEmbed hx (h' * z) * d.diag (b₀ * t) ∈ regularSet d.G d.lie := by
  set w := k * (h' * z) * k⁻¹
  have haG : (⟨a, ha⟩ : ↥(d').AG)⁻¹ = ⟨a⁻¹, (d').AG.inv_mem ha⟩ := rfl
  have hw : w = ((⟨a, ha⟩ : ↥(d').AG)⁻¹ : ↥(d').AG) * g' := by
    rw [haG, hg']; group
  have hwreg : w ∈ regularSet (d').G (d').lie := by
    rw [hw]; exact mul_mem_regularSet_of_mem_AG (d') _ hg'reg
  have hwω : w ∈ ω' := by rw [hw]; exact hω'.2.2.2 _ _ hg'ω
  have hhz : h' * z = k⁻¹ * w * k⁻¹⁻¹ := by simp [w, mul_assoc]
  have hhzreg : h' * z ∈ regularSet (d').G (d').lie := by
    rw [hhz]; exact conj_mem_regularSet (d') k⁻¹ w hwreg
  have hhzω : h' * z ∈ ω' := by rw [hhz]; exact hω'.2.2.1 k⁻¹ w hwω
  have hreg_w : d.fixEmbed hx w * d.diag b ∈ regularSet d.G d.lie :=
    d.isRegularSS_fixEmbed_mul hx w hbT hbfix hbΓ (hcent w hwω) hwreg
  have hreg_hz : d.fixEmbed hx (h' * z) * d.diag b ∈ regularSet d.G d.lie :=
    d.isRegularSS_fixEmbed_mul hx (h' * z) hbT hbfix hbΓ (hcent _ hhzω) hhzreg
  -- the scalar
  have hAG : d.diag (scalarGSpin d.QW c⁻¹) ∈ d.AG := d.AGH_le_AG ⟨c⁻¹, rfl⟩
  have hsc : d.fixEmbed hx (h' * z) * d.diag (b₀ * t) =
      d.diag (scalarGSpin d.QW c⁻¹) * (d.fixEmbed hx (h' * z) * d.diag b) := by
    have hcomm := Subgroup.mem_center_iff.mp (d.AG_le_center hAG)
      (d.fixEmbed hx (h' * z) * d.diag b)
    rw [← hcomm, hb, mul_assoc, ← map_mul, mul_assoc, ← map_mul, mul_inv_cancel, map_one,
      mul_one]
  have hreg_bt : d.fixEmbed hx (h' * z) * d.diag (b₀ * t) ∈ regularSet d.G d.lie := by
    rw [hsc]; exact mul_mem_regularSet_of_mem_AG d ⟨_, hAG⟩ hreg_hz
  refine ⟨?_, hreg_bt⟩
  have hA : g' = ((⟨a, ha⟩ : ↥(d').AG) : ↥(d').G) * w := by rw [hg']
  rw [hA, mul_fixEmbed_of_mem_QC d hx hW' hV' hθ (d.diag b) ⟨a, ha⟩ w hreg_w]
  congr 1
  -- conjugation by `ι(k)`
  have hconj : d.fixEmbed hx w * d.diag b =
      d.fixEmbed hx k * (d.fixEmbed hx (h' * z) * d.diag b) * (d.fixEmbed hx k)⁻¹ := by
    have hc : (d.fixEmbed hx k)⁻¹ * d.diag b = d.diag b * (d.fixEmbed hx k)⁻¹ := by
      rw [← map_inv]; exact (d.commute_fixEmbed_diag hx hbfix.ge k⁻¹).eq
    simp only [w, map_mul, map_inv]
    rw [mul_assoc _ (d.fixEmbed hx k)⁻¹, hc]
    group
  rw [hconj, (hθ.1 ψ).1 _ _ hreg_hz, hb]
  exact d.descended_mul_scalar hx hθ (b₀ * t) c (h' * z) hreg_bt

/-- `Φ(e^Y) = e^{Φ Y}` (`Φ` is an injective algebra map, `map_expA_of_leftInverse`). -/
theorem map_expA_fixAmb (Y : (d').ambient) : Φ (expA F Y) = expA F (Φ Y) := by
  obtain ⟨r, hr⟩ := (Φ).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (d.fixAmb_injective hx))
  have hrΦ : ∀ Y, r (Φ Y) = Y := fun Y => LinearMap.congr_fun hr Y
  exact map_expA_of_leftInverse (Φ).toLinearMap r (fun n => map_pow Φ _ n) (fun n => hrΦ _)

/-- `ι(h' z) diag (b₀ t) = ι(h') diag b₀ · e^{Φ Y' + diag Y}` for `z = e^{Y'}`, `t = e^{Y}`,
`b₀` fixing `W'_x` and `e^{Φ Y' + diag Y} = e^{Φ Y'} e^{diag Y}`. -/
theorem val_fixEmbed_mul_diag_mul_expA {h' z : ↥(d').G} {Y' : (d').ambient}
    (hz : ((z : (d').ambientˣ) : (d').ambient) = expA F Y') {b₀ t : ↥(GSpin d.QW)}
    {Y : CliffordAlgebra d.QW}
    (ht : ((t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F Y)
    (hb₀ : fixedSub x ≤ fixedSub b₀)
    (hadd : expA F (Φ Y' + d.diagLie Y) = expA F (Φ Y') * expA F (d.diagLie Y)) :
    (((d.fixEmbed hx (h' * z) * d.diag (b₀ * t) : ↥d.G) : d.ambientˣ) : d.ambient) =
      (((d.fixEmbed hx h' * d.diag b₀ : ↥d.G) : d.ambientˣ) : d.ambient) *
        expA F (Φ Y' + d.diagLie Y) := by
  have hne : expA F Y ≠ 0 := ht ▸ Units.ne_zero _
  have hc : Commute (((d.diag b₀ : ↥d.G) : d.ambientˣ) : d.ambient) (expA F (Φ Y')) :=
    d.map_expA_fixAmb hx Y' ▸ d.commute_fixAmb_of_fixedSub_le hx hb₀ (expA F Y')
  have e1 : (((d.fixEmbed hx (h' * z) : ↥d.G) : d.ambientˣ) : d.ambient) =
      Φ (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient) * expA F (Φ Y') := by
    rw [map_mul, Subgroup.coe_mul, Units.val_mul, d.coe_fixEmbed_eq hx, d.coe_fixEmbed_eq hx, hz,
      d.map_expA_fixAmb hx]
  have e2 : (((d.diag (b₀ * t) : ↥d.G) : d.ambientˣ) : d.ambient) =
      (((d.diag b₀ : ↥d.G) : d.ambientˣ) : d.ambient) * expA F (d.diagLie Y) := by
    rw [map_mul, Subgroup.coe_mul, Units.val_mul, d.coe_diag_eq_diagLie t, ht,
      d.expA_diagLie hne]
  rw [Subgroup.coe_mul, Units.val_mul, e1, e2, Subgroup.coe_mul, Units.val_mul,
    d.coe_fixEmbed_eq hx, hadd, mul_assoc, ← mul_assoc (expA F (Φ Y')), ← hc.eq]
  simp only [mul_assoc]

/-- `diag Y` commutes with the image of `Φ` when `e^Y ∈ T_x` and `diag Y` is small
(`commute_fixAmb_of_fixedSub_le`, `exists_nhds_commute_of_commute_expA`). -/
theorem commute_diagLie_fixAmb {Uc : Set d.ambient}
    (hUc : ∀ X ∈ Uc, ∀ Z : d.ambient, Commute Z (expA F X) → Commute Z X)
    {t : ↥(GSpin d.QW)} (htT : t ∈ d.torusOf x) {Y : CliffordAlgebra d.QW}
    (ht : ((t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F Y)
    (hY : d.diagLie Y ∈ Uc) (b : (d').ambient) : Commute (d.diagLie Y) (Φ b) := by
  have hne : expA F Y ≠ 0 := ht ▸ Units.ne_zero _
  have hfix : fixedSub x ≤ fixedSub t := fun w hw => by
    have := htT.2 w hw
    simpa [fixedSub, sub_eq_zero] using this
  have h := d.commute_fixAmb_of_fixedSub_le hx hfix b
  rw [d.coe_diag_eq_diagLie t, ht, ← d.expA_diagLie hne] at h
  exact (hUc _ hY _ h.symm).symm

/-- **The finite decomposition of the descended functions near `(h', b₀)`** (Thesis
Prop 12.1.1(i), proof of (12.1.6); Beuzart-Plessis, Astérisque 418, proof of Prop 11.2.1,
(11.2.10)):
for `θ ∈ QC(G(F), χ⁻¹)`, `h' ∈ ω'` semisimple and `q₀ ∈ S(F)/A(F)` with `b₀ = out q₀ ∈ U` (not
necessarily regular in `S`), there are an invariant clopen `Ω'₀ ∋ h'` inside `ω'`, an open
`V₀ ∋ q₀`, finitely many `v_j ∈ U ∩ S ∩ Γ(G,H)`, finite sets `σ_j` of regular points of `Ω'₀` and
weights `β_j` with
`θ(ι(g') diag b) = ∑_j (∑_{y ∈ σ_j} β_j(y) θ(ι(y) diag b)) θ(ι(g') diag v_j)`
for `b = out q`, `q ∈ V₀`, `b ∈ U ∩ Γ(G,H)`, and `g' ∈ Ω'₀` regular. Proof: by
`descended_eq_of_eq_conj_mul_expA`, the local expansion of `θ` at `ι(h') diag b₀` and the product
formula `jHat_fixAmb_product`, the functions `g' ↦ θ(ι(g') diag b)` on the regular points of `Ω'₀`
lie in the span of the finitely many `g' ↦ χ'(a)⁻¹ c_O ĵ^{𝔪₁}(O₁, Φ Y')`; then
`exists_eval_basis_of_mem_span`. -/
theorem exists_local_finite_span_fixEmbed_mul (ψ : NontrivialAddChar F)
    (hxss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (hW' : ¬ IsHypPlane (d').QW) (hV' : ¬ IsHypPlane (d').QV)
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    {ω' : Set ↥(d').G} (hω' : IsInvariantClopen (d') ω')
    {U : Set ↥(GSpin d.QW)}
    (hUfix : ∀ u ∈ U, u ∈ d.torusOf x → fixedSub u = fixedSub x)
    (hcent : ∀ g' ∈ ω', ∀ u ∈ U, u ∈ d.torusOf x → ∀ g : ↥d.G,
      g * (d.fixEmbed hx g' * d.diag u) = (d.fixEmbed hx g' * d.diag u) * g →
      g * d.diag x = d.diag x * g)
    (S : d.TxGammaTorus x U)
    (h' : ↥(d').G) (hh'ω : h' ∈ ω')
    (hss : IsSS F (((h' : ↥(d').G) : (d').ambientˣ) : (d').ambient))
    (q₀ : d.TorusQuot S.val)
    (hb₀U : ((Quotient.out q₀ : ↥S.val) : ↥(GSpin d.QW)) ∈ U) :
    ∃ (Ω'₀ : Set ↥(d').G) (V₀ : Set (d.TorusQuot S.val))
      (k : ℕ) (v : Fin k → ↥(GSpin d.QW))
      (σ : Fin k → Finset ↥(d').G) (β : Fin k → ↥(d').G → ℂ),
      IsInvariantClopen (d') Ω'₀ ∧ Ω'₀ ⊆ ω' ∧ h' ∈ Ω'₀ ∧
      IsOpen V₀ ∧ q₀ ∈ V₀ ∧
      (∀ j, v j ∈ U ∧ v j ∈ S.val ∧ d.IsGammaElt (v j)) ∧
      (∀ j, ∀ y ∈ σ j, y ∈ Ω'₀ ∧ y ∈ regularSet (d').G (d').lie) ∧
      ∀ q ∈ V₀,
        ((Quotient.out q : ↥S.val) : ↥(GSpin d.QW)) ∈ U →
        d.IsGammaElt (Quotient.out q : ↥S.val) →
        ∀ g' ∈ Ω'₀, g' ∈ regularSet (d').G (d').lie →
          θ (d.fixEmbed hx g' * d.diag (Quotient.out q : ↥S.val)) =
            ∑ j : Fin k,
              (∑ y ∈ σ j, β j y * θ (d.fixEmbed hx y * d.diag (Quotient.out q : ↥S.val))) *
                θ (d.fixEmbed hx g' * d.diag (v j)) := by
  classical
  obtain ⟨hST, u₀, -, hu₀Γ, hu₀S⟩ := S.property
  set b₀ : ↥(GSpin d.QW) := ((Quotient.out q₀ : ↥S.val) : ↥(GSpin d.QW)) with hb₀def
  have hb₀S : b₀ ∈ S.val := (Quotient.out q₀).property
  have hb₀T : b₀ ∈ d.torusOf x := hST hb₀S
  have hb₀fix := hUfix b₀ hb₀U hb₀T
  have hb₀ss : IsSS F (((b₀ : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW) :=
    isSS_of_mem_torusOf d hu₀Γ (by rw [hu₀S]; exact hb₀S)
  have hcent₀ := hcent h' hh'ω b₀ hb₀U hb₀T
  have hg₀ss := d.isSS_fixEmbed_mul_of_isSS hx h' hb₀fix hb₀ss hss
  have hI := d.isIdealSum_fixAmb hx hxss h' hb₀T hb₀fix hb₀ss hcent₀ hss
  obtain ⟨c, hcfin, ω₀, hω₀, hexp⟩ := (hθ.1 ψ).2 _ hg₀ss
  obtain ⟨ωr, hωr, hreg⟩ := d.exists_nhds_isRegularSS_lieCentralizer_of_mul_expA _ hg₀ss
  obtain ⟨Ua, hUa, hadd⟩ := expA_add_of_commute F (A := d.ambient)
  obtain ⟨Uc, hUc, hcomm⟩ := exists_nhds_commute_of_commute_expA F (A := d.ambient)
  have := isTopologicalRing_of_moduleTopology F d.ambient
  obtain ⟨ω₁, hω₁, hω₁₂⟩ := exists_nhds_zero_half (inter_mem hω₀ hωr)
  -- the `G'_x` side
  have hΦc : Continuous (Φ) := IsModuleTopology.continuous_of_linearMap (Φ).toLinearMap
  have hω'₀ : (Φ) ⁻¹' (ω₁ ∩ Ua) ∈ 𝓝 (0 : (d').ambient) :=
    hΦc.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact inter_mem hω₁ hUa)
  obtain ⟨Ω, hΩ, hh'Ω, hΩdec⟩ :=
    exists_isInvariantClopen_forall_eq_AG_mul_conj_mul_expA (d') h' hss hω'₀
  -- the torus side
  let dl : CliffordAlgebra d.QW →ₗ[F] d.ambient := LinearMap.prod LinearMap.id
    (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)).toLinearMap
  have hdl : ∀ Y, dl Y = d.diagLie Y := fun _ => rfl
  have hω₂ : dl ⁻¹' (ω₁ ∩ Ua ∩ Uc) ∈ 𝓝 (0 : CliffordAlgebra d.QW) :=
    (IsModuleTopology.continuous_of_linearMap dl).continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact inter_mem (inter_mem hω₁ hUa) hUc)
  obtain ⟨V₀, hV₀o, hq₀V, hV₀⟩ := d.exists_open_nhds_torusQuot_expA S q₀ hω₂
  -- the choices
  set Ω'₀ := Ω ∩ ω'
  let P := {g' : ↥(d').G // g' ∈ Ω'₀ ∧ g' ∈ regularSet (d').G (d').lie}
  let I := {q : d.TorusQuot S.val // q ∈ V₀ ∧ ((Quotient.out q : ↥S.val) : ↥(GSpin d.QW)) ∈ U ∧
    d.IsGammaElt (Quotient.out q : ↥S.val)}
  choose aP haP kP zP _hzP hgP YP hYPω hYPc hzPY using fun p : P => hΩdec p.val p.property.1.1
  choose cI tI YI htIS hYIS hYIω htIY hbI using fun q : I => hV₀ q.val q.property.1
  set sO := hcfin.toFinset
  let φ : ↥sO → P → ℂ := fun O p =>
    ((((χ.restrictFix hx hW' hV').toHom ⟨aP p, haP p⟩)⁻¹ : Circle) : ℂ) * c O *
      jHat (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag b₀ : ↥d.G) : d.ambientˣ))
        (d.lieMapFixAmb hx h') d.bilin ψ (hI.nilOrbitEquiv.symm O).1 (Φ (YP p))
  let f : I → P → ℂ := fun q p => θ (d.fixEmbed hx p.val * d.diag (Quotient.out q.val : ↥S.val))
  have key : ∀ q p, f q p = ∑ O : ↥sO,
      jHat (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag b₀ : ↥d.G) : d.ambientˣ))
        (d.lieOrthFixAmb hx h' b₀) d.bilin ψ (hI.nilOrbitEquiv.symm O).2 (d.diagLie (YI q)) *
        φ O p := by
    intro q p
    have hbT : ((Quotient.out q.val : ↥S.val) : ↥(GSpin d.QW)) ∈ d.torusOf x :=
      hST (Quotient.out q.val).property
    have hbfix := hUfix _ q.property.2.1 hbT
    obtain ⟨h1, hregC⟩ := d.descended_eq_of_eq_conj_mul_expA hx hW' hV' hθ ψ hω' (haP p)
      (hgP p) p.property.1.2 p.property.2 (hbI q) hbT hbfix q.property.2.2
      (fun g'' hg'' => hcent g'' hg'' _ q.property.2.1 hbT)
    have hYΦ := d.commute_diagLie_fixAmb hx hcomm (hST (htIS q)) (htIY q) (hYIω q).2
    have hY₁m : Φ (YP p) ∈ d.lieMapFixAmb hx h' :=
      (d.mem_lieMapFixAmb hx h').mpr ⟨YP p, hYPc p, rfl⟩
    have hY₂m : d.diagLie (YI q) ∈ d.lieOrthFixAmb hx h' b₀ :=
      d.diagLie_mem_lieOrthFixAmb hx h' hb₀S (hYIS q) hYΦ
    have hX𝔥 : Φ (YP p) + d.diagLie (YI q) ∈
        lieCentralizer d.lie (((d.fixEmbed hx h' * d.diag b₀ : ↥d.G) : d.ambientˣ) : d.ambient) :=
      add_mem (hI.le₁ hY₁m) (hI.le₂ hY₂m)
    have hXω := hω₁₂ _ (hYPω p).1 _ (hYIω q).1.1
    have hval := d.val_fixEmbed_mul_diag_mul_expA hx (h' := h') (hzPY p) (htIY q) hb₀fix.ge
      (hadd _ (hYPω p).2 _ (hYIω q).1.2 (hYΦ _).symm)
    have hXreg := hreg _ hXω.2 hX𝔥 _ hval hregC
    simp only [f]
    rw [h1, hexp _ hXω.1 hX𝔥 hXreg _ hval,
      finsum_eq_sum_of_support_subset (s := sO) _
        (fun O hO => hcfin.mem_toFinset.2 (Function.support_mul_subset_left _ _ hO)),
      ← Finset.sum_coe_sort sO, Finset.mul_sum]
    refine Finset.sum_congr rfl fun O _ => ?_
    have hj := d.jHat_fixAmb_product hx ψ h' hb₀T hb₀fix hb₀ss hcent₀ hss hI
      (hI.nilOrbitEquiv.symm O).1 (hI.nilOrbitEquiv.symm O).2 hY₁m hY₂m hXreg
    rw [Prod.mk.eta, Equiv.apply_symm_apply] at hj
    rw [hdl, hj]
    simp only [φ]
    ring
  have hf : ∀ q, f q ∈ Submodule.span ℂ (Set.range φ) := fun q => by
    have hq : f q = ∑ O : ↥sO,
        jHat (grpCentralizer d.G ((d.fixEmbed hx h' * d.diag b₀ : ↥d.G) : d.ambientˣ))
          (d.lieOrthFixAmb hx h' b₀) d.bilin ψ (hI.nilOrbitEquiv.symm O).2 (d.diagLie (YI q)) •
          φ O := funext fun p => by rw [key q p]; simp [Finset.sum_apply]
    rw [hq]
    exact Submodule.sum_mem _ fun O _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨O, rfl⟩)
  obtain ⟨k, v, σ, β, hβ⟩ := exists_eval_basis_of_mem_span f φ hf
  refine ⟨Ω'₀, V₀, k, fun j => (Quotient.out (v j).val : ↥S.val),
    fun j => (σ j).map (Function.Embedding.subtype _),
    fun j y => if h : y ∈ Ω'₀ ∧ y ∈ regularSet (d').G (d').lie then β j ⟨y, h⟩ else 0,
    ⟨hΩ.1.inter hω'.1, hΩ.2.1.inter hω'.2.1,
      fun g y hy => ⟨hΩ.2.2.1 g y hy.1, hω'.2.2.1 g y hy.2⟩,
      fun a y hy => ⟨hΩ.2.2.2 a y hy.1, hω'.2.2.2 a y hy.2⟩⟩,
    Set.inter_subset_right, ⟨hh'Ω, hh'ω⟩, hV₀o, hq₀V,
    fun j => ⟨(v j).property.2.1, (Quotient.out (v j).val).property, (v j).property.2.2⟩, ?_, ?_⟩
  · intro j y hy
    obtain ⟨p, -, rfl⟩ := Finset.mem_map.mp hy
    exact p.property
  · intro q hqV hqU hqΓ g' hg'Ω hg'reg
    have h := hβ ⟨q, hqV, hqU, hqΓ⟩ ⟨g', hg'Ω, hg'reg⟩
    simp only [f] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [p.property]

end GGPData

end GSpinGGP
