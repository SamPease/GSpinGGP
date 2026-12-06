/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DescentDomainCore
import GSpinGGP.Foundations.GSpinExp
import GSpinGGP.GGP.LeviLie

/-!
# The descent domain at a semisimple `x`

* `eventually_exists_fixEmbed_mul_eq`: for `Y ∈ 𝔤_x` near `0`,
  `diag(x) e^Y = ι(y'') · diag(x) e` with `y'' ∈ G'_x` near `1` and `e` near `1` commuting with
  `diag x` and with the image of `C(W'_x) × C(V'_x)`: write `Y = Φ(Y') + Z` linearly in `Y`
  (`exists_commute_fixAmb_sub`, `𝔤_x = Φ(𝔤'_x) + 𝔠`), then `e^Y = Φ(e^{Y'}) e^Z`;
* `exists_invariantClopen_covering`: an invariant clopen `Ω ∋ diag x` whose elements on the
  diagonal are conjugate, up to scalars, to `ι(y') u` with `y'` and `u` in given neighbourhoods
  (from a good neighbourhood at `diag x`, Waldspurger 2010, §3.1, `waldspurger_goodNbhd`);
* `exists_descentDomain`: the descent domain of Thesis Prop 12.1.1(i) (BP Astérisque 418, §11.2,
  p. 242), assembled from `exists_descentDomain_core` and the covering.
-/

noncomputable section

open Filter Topology
open scoped Pointwise

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

set_option quotPrecheck false in
/-- The algebra map `C(W'_x) × C(V'_x) → C(W) × C(V)` induced by `W'_x ↪ W`, `V'_x ↪ V`. -/
local notation "Φ" =>
  (CliffordAlgebra.map (GGPData.fixIsoW _ x)).prodMap (CliffordAlgebra.map (GGPData.fixIsoV _ hx))

set_option quotPrecheck false in
/-- The descent datum `(W'_x, V'_x)`. -/
local notation "d'" => GGPData.restrictFix _ x hx

omit [IsUltrametricDist F] in
/-- The value of `ι(y'')` is `Φ` of the value of `y''`. -/
theorem coe_fixEmbed_eq (y : (d.restrictFix x hx).G) :
    (((d.fixEmbed hx y : ↥d.G) : d.ambientˣ) : d.ambient) =
      Φ (((y : (d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) :
        (d.restrictFix x hx).ambient) :=
  rfl

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
theorem eventually_exists_fixEmbed_mul_eq {O' : Set (d.restrictFix x hx).G}
    (hO' : O' ∈ 𝓝 (1 : (d.restrictFix x hx).G)) {O : Set ↥d.G} (hO : O ∈ 𝓝 (d.diag x)) :
    ∀ᶠ Y in 𝓝 (0 : d.ambient), Y ∈ d.lie →
      (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) * Y =
        Y * (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) →
      ∀ w : ↥d.G, ((w : d.ambientˣ) : d.ambient) = expA F Y →
      ∃ y'' ∈ O', ∃ e : ↥d.G, d.diag x * e ∈ O ∧
        (∀ b, Commute (((e : ↥d.G) : d.ambientˣ) : d.ambient) (Φ b)) ∧
        Commute (((e : ↥d.G) : d.ambientˣ) : d.ambient)
          (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) ∧
        d.diag x * w = d.fixEmbed hx y'' * (d.diag x * e) := by
  classical
  set dxv : d.ambient := (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) with hdxv
  set Φa := (CliffordAlgebra.map (GGPData.fixIsoW d x)).prodMap
    (CliffordAlgebra.map (GGPData.fixIsoV d hx)) with hΦa
  let S : Submodule F d.ambient := (Subalgebra.centralizer F (Set.range Φa)).toSubmodule
  let M : Submodule F d.ambient :=
    d.lie.toSubmodule ⊓ (Subalgebra.centralizer F ({dxv} : Set d.ambient)).toSubmodule
  let L' : Submodule F (d').ambient := (d').lie.toSubmodule
  let T : (L' × S) →ₗ[F] d.ambient :=
    Φa.toLinearMap ∘ₗ L'.subtype ∘ₗ LinearMap.fst F L' S + S.subtype ∘ₗ LinearMap.snd F L' S
  have hMT : M ≤ LinearMap.range T := by
    rintro Y ⟨hYl, hYc⟩
    have hYc' : dxv * Y = Y * dxv := (Subalgebra.mem_centralizer_iff F).1 hYc dxv rfl
    obtain ⟨Y', hY'l, hY'⟩ := d.exists_commute_fixAmb_sub hx hYl hYc'
    refine ⟨(⟨Y', hY'l⟩, ⟨Y - Φa Y', (Subalgebra.mem_centralizer_iff F).2 ?_⟩), ?_⟩
    · rintro _ ⟨b, rfl⟩
      exact ((hY' b).eq).symm
    · simp [T]
  obtain ⟨R, hR⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨s, hs⟩ := LinearMap.exists_extend
    (L'.subtype ∘ₗ LinearMap.fst F L' S ∘ₗ R ∘ₗ Submodule.inclusion hMT)
  have hsplit : ∀ Y (hY : Y ∈ M), s Y ∈ (d').lie ∧ ∀ b, Commute (Y - Φa (s Y)) (Φa b) := by
    intro Y hY
    set p := R (Submodule.inclusion hMT ⟨Y, hY⟩)
    have hsY : s Y = (p.1 : (d').ambient) := by
      have := congr($hs ⟨Y, hY⟩)
      simpa using this
    have hTp : T p = Y := by
      have := congr((($hR (Submodule.inclusion hMT ⟨Y, hY⟩) : LinearMap.range T) : d.ambient))
      simpa [p] using this
    have hZ : Y - Φa (s Y) = (p.2 : d.ambient) := by
      rw [hsY]; nth_rewrite 1 [← hTp]; simp [T]
    refine ⟨by rw [hsY]; exact p.1.2, fun b => ?_⟩
    rw [hZ]
    exact (((Subalgebra.mem_centralizer_iff F).1 p.2.2 (Φa b) ⟨b, rfl⟩).symm)
  -- continuity
  have hsc : Continuous s := IsModuleTopology.continuous_of_linearMap s
  have hΦc : Continuous Φa.toLinearMap := IsModuleTopology.continuous_of_linearMap _
  have hzc : Continuous fun Y : d.ambient => Y - Φa (s Y) :=
    continuous_id.sub (hΦc.comp hsc)
  have hs0 : Tendsto s (𝓝 0) (𝓝 0) := by simpa using hsc.tendsto (0 : d.ambient)
  have hΦs0 : Tendsto (fun Y => Φa (s Y)) (𝓝 0) (𝓝 0) := by
    have := (hΦc.comp hsc).tendsto (0 : d.ambient)
    simp only [Function.comp_def, map_zero] at this
    exact this
  have hz0 : Tendsto (fun Y : d.ambient => Y - Φa (s Y)) (𝓝 0) (𝓝 0) := by
    simpa using hzc.tendsto (0 : d.ambient)
  obtain ⟨Ua, hUa, hadd⟩ := expA_add_of_commute F (A := d.ambient)
  have h1 := hs0.eventually (eventually_expA_mem_G d')
  have h2 := hs0.eventually (eventually_mul_expA_mem (F := F) (G := (d').G) (x := 1) hO')
  have h3 := hz0.eventually (eventually_mul_expA_mem (F := F) (G := d.G) (x := d.diag x) hO)
  have h4 := hΦs0.eventually hUa
  have h5 := hz0.eventually hUa
  have h6 := hs0.eventually (eventually_map_expA (F := F) Φa.toLinearMap (fun X n => map_pow Φa X n))
  filter_upwards [h1, h2, h3, h4, h5, h6] with Y e1 e2 e3 e4 e5 e6 hYl hYc w hw
  have hYM : Y ∈ M := ⟨hYl, (Subalgebra.mem_centralizer_iff F).2 (by
    rintro _ rfl; exact hYc)⟩
  obtain ⟨hY'l, hZc⟩ := hsplit Y hYM
  set Y' := s Y
  set Z := Y - Φa Y'
  obtain ⟨y'', hy''⟩ : ∃ g : ↥(d').G, ((g : (d').ambientˣ) : (d').ambient) = expA F Y' :=
    e1 hY'l
  have hy''O : y'' ∈ O' := e2 y'' (by rw [hy'', OneMemClass.coe_one, Units.val_one, one_mul])
  have hfE : (((d.fixEmbed hx y'' : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (Φa Y') := by
    rw [coe_fixEmbed_eq, hy'']; exact e6
  have hYsplit : Y = Φa Y' + Z := (add_sub_cancel _ _).symm
  have hw' : ((w : d.ambientˣ) : d.ambient) =
      (((d.fixEmbed hx y'' : ↥d.G) : d.ambientˣ) : d.ambient) * expA F Z := by
    rw [hw, hfE, ← hadd _ e4 _ e5 (hZc Y').symm, ← hYsplit]
  set e : ↥d.G := (d.fixEmbed hx y'')⁻¹ * w with he
  have hev : ((e : d.ambientˣ) : d.ambient) = expA F Z := by
    rw [he, Subgroup.coe_mul, Units.val_mul, hw', Subgroup.coe_inv, ← mul_assoc,
      Units.inv_mul, one_mul]
  have hcx : d.diag x * d.fixEmbed hx y'' = d.fixEmbed hx y'' * d.diag x := by
    apply Subtype.ext; apply Units.ext
    simp only [Subgroup.coe_mul, Units.val_mul]
    rw [coe_fixEmbed_eq]
    exact (d.commute_fixAmb_of_fixedSub_le hx le_rfl _).eq
  refine ⟨y'', hy''O, e, e3 _ ?_, fun b => ?_, ?_, ?_⟩
  · rw [Subgroup.coe_mul, Units.val_mul, hev]
  · rw [hev]; exact (commute_expA_of_commute (F := F) (hZc b).symm).symm
  · rw [hev]
    refine (commute_expA_of_commute (F := F) ?_).symm
    exact Commute.sub_right (hYc : Commute dxv Y) (d.commute_fixAmb_of_fixedSub_le hx le_rfl Y')
  · rw [he, ← mul_assoc, ← mul_assoc, ← hcx]; group

omit [IsUltrametricDist F] in
/-- If `W` is not a hyperbolic plane, the first component of an element of `A_G` is a scalar. -/
theorem exists_fst_eq_scalarGSpin_of_mem_AG (hW : ¬ IsHypPlane d.QW) {a : ↥d.G} (ha : a ∈ d.AG) :
    ∃ c : Fˣ, d.fst a = scalarGSpin d.QW c := by
  obtain ⟨⟨a₁, a₂⟩, ⟨ha₁, -⟩, rfl⟩ := ha
  have ha' : a₁ ∈ (scalarGSpin d.QW).range := by
    unfold splitCentralGSpin at ha₁; rwa [ite_eq_right_of_eq_false _ _ (eq_false hW)] at ha₁
  obtain ⟨c, hc⟩ := ha'
  exact ⟨c, hc.symm⟩

/-- **Covering by the descent data** (Thesis (6.5.2) and Lemma 6.5.4; BP Astérisque 418, (11.1.2)
and Lemma 11.1.1, p. 236, and §11.2, (11.2.11) p. 243, (11.2.12) pp. 243–244; from the good
neighbourhoods of Waldspurger 2010, §3.1). Given `U ∋ x` open in `T_x` and `ω' ∋ 1`
open in `G'_x`, there is an invariant clopen `Ω ∋ diag x` such that every `t` with `diag t ∈ Ω`
is conjugate, up to a scalar, to `ι(y') u` with `diag y' ∈ ω'` and `u ∈ U ∩ T_x`. -/
theorem exists_invariantClopen_covering
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (hW : ¬ IsHypPlane d.QW) {U : Set ↥(GSpin d.QW)} (hxU : x ∈ U)
    (hUo : IsOpen (Subtype.val ⁻¹' U : Set ↥(d.torusOf x)))
    {ω' : Set (d.restrictFix x hx).G} (hω'o : IsOpen ω')
    (h1ω' : (1 : (d.restrictFix x hx).G) ∈ ω') :
    ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ d.diag x ∈ Ω ∧
      ∀ t : ↥(GSpin d.QW), d.diag t ∈ Ω →
        ∃ (g : ↥(GSpin d.QW)) (c : Fˣ) (y' : ↥(GSpin (d.restrictFix x hx).QW))
          (u : ↥(GSpin d.QW)), u ∈ U ∧ u ∈ d.torusOf x ∧ (d.restrictFix x hx).diag y' ∈ ω' ∧
          g * t * g⁻¹ = GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u *
            scalarGSpin d.QW c := by
  classical
  set dx : ↥d.G := d.diag x with hdx
  -- (1) `U` is cut out of `T_x` by an open `V ⊆ GSpin(W)`
  obtain ⟨V, hVo, hVU⟩ := isOpen_induced_iff.mp hUo
  have hUV : ∀ u : ↥(GSpin d.QW), u ∈ d.torusOf x → u ∈ V → u ∈ U := fun u hu huV => by
    have : (⟨u, hu⟩ : ↥(d.torusOf x)) ∈ (Subtype.val ⁻¹' V : Set ↥(d.torusOf x)) := huV
    rw [hVU] at this; exact this
  have hxV : x ∈ V := by
    have : (⟨x, d.self_mem_torusOf x⟩ : ↥(d.torusOf x)) ∈
        (Subtype.val ⁻¹' U : Set ↥(d.torusOf x)) := hxU
    rw [← hVU] at this; exact this
  have hO : d.fst ⁻¹' V ∈ 𝓝 dx := (d.continuous_fst.isOpen_preimage V hVo).mem_nhds hxV
  have hO' : (d').fst ⁻¹' {y | (d').diag y ∈ ω'} ∈ 𝓝 (1 : (d').G) := by
    refine ((GGPData.continuous_fst (d')).isOpen_preimage _
      (hω'o.preimage (continuous_diag (d')))).mem_nhds ?_
    simpa using h1ω'
  -- (2) the splitting near `0`, and a good neighbourhood at `diag x` inside it
  obtain ⟨ω₀, hω₀, hsplit⟩ := (d.eventually_exists_fixEmbed_mul_eq hx hO' hO).exists_mem
  obtain ⟨ω, E, Ω₂, hωlie, h0, -, -, -, -, -, -, -, ⟨e, he⟩, hΩo, hΩc, hΩinv, hΩeq,
      ⟨K, hK, hKsub⟩, hsmall⟩ := waldspurger_goodNbhd d dx (isSS_diag_of_isSS d hss) hω₀
  refine ⟨(d.AG : Set ↥d.G) * Ω₂, d.isInvariantClopen_AG_mul hΩo hΩc hΩinv hK hKsub, ?_, ?_⟩
  · have h1E : (1 : ↥d.G) ∈ E := by
      have h := he ⟨0, h0⟩
      rw [show ((⟨0, h0⟩ : ↥ω) : d.ambient) = 0 from rfl, expA_zero_eq_one] at h
      have : ((e ⟨0, h0⟩ : ↥E) : ↥d.G) = 1 := Subtype.ext (Units.ext h)
      rw [← this]; exact (e ⟨0, h0⟩).property
    refine ⟨1, d.AG.one_mem, dx, ?_, one_mul _⟩
    rw [hΩeq]
    exact ⟨1, 1, h1E, by simp⟩
  · intro t ht
    obtain ⟨a, ha, w₀, hw₀, hat⟩ := ht
    rw [hΩeq] at hw₀
    obtain ⟨y, z, hzE, rfl⟩ := hw₀
    set X : ↥ω := e.symm ⟨z, hzE⟩ with hX
    have hzX : ((z : d.ambientˣ) : d.ambient) = expA F (X : d.ambient) := by
      have := he X; rw [hX, e.apply_symm_apply] at this; exact this
    obtain ⟨g', hg'x, Y, hYω₀, hXY⟩ := hsmall X X.2
    have hg'i : g'⁻¹ * dx = dx * g'⁻¹ := by
      calc g'⁻¹ * dx = g'⁻¹ * (dx * g') * g'⁻¹ := by group
        _ = g'⁻¹ * (g' * dx) * g'⁻¹ := by rw [hg'x]
        _ = dx * g'⁻¹ := by group
    set w : ↥d.G := g'⁻¹ * z * g' with hw
    have hwv : ((w : d.ambientˣ) : d.ambient) = expA F Y := by
      rw [hw, Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul, hzX, hXY,
        expA_conj_G d g' Y]
      simp [mul_assoc]
    have hYc : Y ∈ lieCentralizer d.lie (((dx : ↥d.G) : d.ambientˣ) : d.ambient) := by
      have hg : ((g'⁻¹ : ↥d.G) : d.ambientˣ) ∈ grpCentralizer d.G ((dx : ↥d.G) : d.ambientˣ) :=
        ⟨(g'⁻¹).2, Subgroup.mem_centralizer_singleton_iff.mpr (congrArg Subtype.val hg'i)⟩
      have h := conj_mem_lieCentralizer d.conj_mem_lie_of_mem hg (hωlie X.2)
      convert h using 1
      rw [hXY]
      simp [mul_assoc]
    obtain ⟨hYl, hYx⟩ := mem_lieCentralizer.mp hYc
    obtain ⟨y'', hy''O, e', he'O, he'Φ, he'x, hsplitEq⟩ := hsplit Y hYω₀ hYl hYx w hwv
    have hconj : y * (dx * z) * y⁻¹ = (y * g') * (dx * w) * (y * g')⁻¹ := by
      calc y * (dx * z) * y⁻¹ = y * (dx * g') * w * g'⁻¹ * y⁻¹ := by rw [hw]; group
        _ = y * (g' * dx) * w * g'⁻¹ * y⁻¹ := by rw [hg'x]
        _ = (y * g') * (dx * w) * (y * g')⁻¹ := by group
    obtain ⟨c, hc⟩ := exists_fst_eq_scalarGSpin_of_mem_AG d hW ha
    -- (3) `x e₁ ∈ T_x`
    have he₁T : d.fst e' ∈ d.torusOf x := by
      refine mem_torusOf_of_commute d ?_ (fun v hv => ?_)
      · exact (congrArg Prod.fst he'x.eq).symm
      · set v' := (d.fixEquiv x).symm ⟨v, hv⟩ with hv'
        have hvv : d.fixIsoW x v' = v := by
          rw [fixIsoW_apply, hv', LinearEquiv.apply_symm_apply]
        have h : (((e' : ↥d.G) : d.ambientˣ) : d.ambient).1 *
            CliffordAlgebra.map (d.fixIsoW x) (CliffordAlgebra.ι (d').QW v') =
            CliffordAlgebra.map (d.fixIsoW x) (CliffordAlgebra.ι (d').QW v') *
              (((e' : ↥d.G) : d.ambientˣ) : d.ambient).1 :=
          congrArg Prod.fst (he'Φ (CliffordAlgebra.ι (d').QW v', 0)).eq
        rw [CliffordAlgebra.map_apply_ι, hvv] at h
        exact h.symm
    have huT : x * d.fst e' ∈ d.torusOf x := (d.torusOf x).mul_mem (d.self_mem_torusOf x) he₁T
    refine ⟨(d.fst (y * g'))⁻¹, c, (d').fst y'', x * d.fst e', hUV _ huT ?_, huT, hy''O, ?_⟩
    · have : d.fst (dx * e') ∈ V := he'O
      simpa [hdx, map_mul, fst_diag] using this
    · set A := d.fst (y * g') with hA
      set B := GSpin.map (d.fixIsoW x) (d').nondeg (GGPData.fst (d') y'') * (x * d.fst e') with hB
      set sc := scalarGSpin d.QW c with hsc
      have ht : t = sc * (A * B * A⁻¹) := by
        have h := congrArg d.fst hat
        rw [hconj, hsplitEq] at h
        change d.fst (d.diag t) = _
        rw [← h]
        simp only [map_mul, map_inv, fst_diag, fst_fixEmbed, hA, hB, hsc, hc]
      have hcA : sc * A⁻¹ = A⁻¹ * sc := (scalarGSpin_commute d.QW c A⁻¹).eq
      have hcB : sc * B = B * sc := (scalarGSpin_commute d.QW c B).eq
      rw [ht]
      calc A⁻¹ * (sc * (A * B * A⁻¹)) * A⁻¹⁻¹ = (sc * A⁻¹) * (A * B * A⁻¹) * A⁻¹⁻¹ := by
            rw [hcA]; group
        _ = sc * B := by group
        _ = B * sc := hcB

/-- **Descent domain at a semisimple `x`** (Thesis Prop 12.1.1(i), (6.5.2) and Lemma 6.5.4;
BP Astérisque 418, (11.1.2) and Lemma 11.1.1, p. 236, and §11.2, (11.2.11) p. 243, (11.2.12)
pp. 243–244; from the good neighbourhoods of Waldspurger 2010, §3.1). For neighbourhoods `N` of
`x` and `N'` of `1` there are an invariant clopen `ω' ∋ 1` of `G'_x`, a closed `U ∋ x` contained in
`Z(x)`, open in `Z(x)` and in `T_x`, stable under scalars and under conjugation by every `g` with
`g x g⁻¹ = ± x`, and an invariant clopen `Ω ∋ diag x` of `G`, such that:
* on `U ∩ T_x`, `W'_u = W'_x` and `Δ(u) = Δ(x)`;
* (covering) every `t` with `diag t ∈ Ω` is conjugate, up to a scalar, to `ι(y') u` with
  `diag y' ∈ ω'` and `u ∈ U ∩ T_x`;
* (rigidity) a conjugation between two such elements, up to a scalar, maps `x` to `± x`;
* `ω'` is stable under the twists by those `g` with `g x g⁻¹ = ± x`;
* (transport) the centralizer of `ι(y') u` lies in `Z(x)`, and
  `D^G(ι(y') u) = D^{G'_x}(y') D^G(u)`;
* (smallness) every `u ∈ U` is `h k h⁻¹ c` with `h ∈ Z(x)`, `k ∈ N ∩ Z(x)` and `c` a scalar, and
  every `z ∈ ω'` is conjugate into `N'` modulo `A_{G'_x}`.

Only one direction of the covering is asserted (the part of `Ω` on `diag(GSpin(W))` lies in the
conjugates of the domain); this suffices because the integrand is cut off by the indicator
functions of `ω'` and `U ∩ T_x`.

Differences from the printed statement:
* printed: `Ω_x ⊆ G_x(F)` open; here `U ⊆ Z(x)` and `U ∩ Z(x)` is open in `Z(x) ⊇ G_x(F)`;
* printed: `Ω_x` completely `Z_G(x)(F)`-invariant; here `U` is `F^×`-stable and invariant under
  `{g : g x g⁻¹ = ± x}`, since classes are taken modulo scalars;
* `W` is not a hyperbolic plane: that case is treated separately
  (`tendsto_mGeomS_of_isHypPlane_W`);
* `W'_x` is not a hyperbolic plane: a restriction, to be removed (it occurs, e.g. for `W` a
  hyperbolic plane plus an anisotropic plane `E` and `x` a nontrivial rotation of `E`). -/
theorem exists_descentDomain
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (hW : ¬ IsHypPlane d.QW) (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW)
    {N : Set ↥(GSpin d.QW)} (hN : N ∈ 𝓝 x) {N' : Set ↥(d.restrictFix x hx).G}
    (hN' : N' ∈ 𝓝 (1 : ↥(d.restrictFix x hx).G)) :
    ∃ (ω' : Set ↥(d.restrictFix x hx).G) (U : Set ↥(GSpin d.QW)) (Ω : Set ↥d.G),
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
        (∀ g : ↥(GSpin d.QW),
          g * (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) =
            (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) * g →
          g * x = x * g) ∧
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
        (a : ↥(d.restrictFix x hx).G)⁻¹ * (b * z * b⁻¹) ∈ N') := by
  obtain ⟨ω', U, hω', h1ω', hxU, hUcl, hUo, hUoT, hUsc, hUpm, hUfix, hrig, htw, htr, hUZ, hUred,
    hsm⟩ := d.exists_descentDomain_core hx hss hW hW' hN hN'
  obtain ⟨Ω, hΩ, hxΩ, hcov⟩ := d.exists_invariantClopen_covering hx hss hW hxU hUoT hω'.1 h1ω'
  exact ⟨ω', U, Ω, hω', h1ω', hxU, hUcl, hUo, hUoT, hUsc, hUpm, hΩ, hxΩ, hUfix, hcov, hrig, htw,
    htr, hUZ, hUred, hsm⟩

end GGPData

end GSpinGGP
