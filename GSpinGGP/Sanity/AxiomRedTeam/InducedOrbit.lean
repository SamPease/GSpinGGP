/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.InducedOrbit
import GSpinGGP.TraceFormula.OrbitChoiceLeviInduced
import GSpinGGP.Sanity.AxiomRedTeam.HarishChandraLevi
import GSpinGGP.Sanity.AxiomRedTeam.Common
import GSpinGGP.Sanity.WeightAudit
import GSpinGGP.Sanity.GL2IsMx
import GSpinGGP.Literature.KottwitzClay
import GSpinGGP.Literature.Waldspurger

/-!
# Red-team checks: induction of regular nilpotent orbits from a Levi subgroup

Checks of `waldspurger_regular_isInducedFrom` (`Literature/InducedOrbit.lean`). Every check below
except the last two is proved without the axiom.

* **Topology.** `IsInducedFrom` is read in the module topology of `C(W) × C(V)`
  (`ambient_isModuleTopology`), which is not discrete (`ambient_not_discrete`), so "contains a
  nonempty open subset of `O₁ + 𝔲_y`" does not collapse to "meets `O₁ + 𝔲_y`".
* **(V) `M = G`.** For a flag Levi datum with empty flags, both conjuncts hold for every datum,
  every `y` and every regular orbit `O`, with `O₁ = O` (`check_empty_flags`).
* **(V) residue characteristic `2`.** At `toyD` over `ℚ_[2]`, empty flags, `y = 1`, the zero orbit
  is regular and both conjuncts hold (`check_toyD_q2`): the hypotheses are satisfiable.
* **(V) nonempty flag, but `𝔲 = 0`.** At `hypVData` (`V` a hyperbolic plane, so `GSpin(V)` is a
  torus), a flag Levi datum with `0 < L.FV.len`, `y = 1`, the zero orbit: both conjuncts hold
  (`check_hypVData`). No proper parabolic subalgebra is tested here.
* **(V) nonabelian group, proper Levi, nonzero regular orbit.** At `gl2Data`
  (`G ≅ GL₁ × GL₂`) with the torus Levi `gl2Levi` (`M ≠ G`), `y = 1`: the orbit `O` of
  `(0, ι(f₂) ι(f₁))` (`f = gl2Basis`) is regular and nonzero, it is induced from the zero orbit of `𝔪` through the
  open set `{0}ᶜ` (the whole space would not do, since `0 ∈ 𝔲 ∖ O`), and the `𝔪`-part of every
  element of `O ∩ (𝔪 + 𝔲)` is `0` (`check_gl2Data_properLevi`). At the non-central semisimple
  `y = (1, t_c)`, `c ≠ 1`, `𝔲_y = 0` and both conjuncts hold at the zero orbit
  (`check_gl2Data_noncentral_ss`).
* **Vacuity matches the source.** If `W` is not quasi-split, there is no regular nilpotent orbit of
  `𝔤` at `y = 1` (`check_non_quasiSplit_nilReg_empty`, from the theorems
  `jantzen_regularNil_partition` and `jantzen_finrank_soCentMat_ge`): the axiom then says nothing, as in Waldspurger ("la question
  est vide").
* **(C) consumers.** `orbitChoice_isInducedFrom_iff_of_conj'` and `..._swap'`
  (`TraceFormula/OrbitChoiceLeviInduced.lean`) apply the axiom to discharge the hypotheses `hE`,
  `hU` of `orbitChoice_isInducedFrom_iff_of_conj` and its twin: the axiom's form fits them with
  no further hypothesis.
* **Automation.** `automation_probe`: with the axiom applied at the `gl2Data` instance and its
  conjuncts in context, `grind` and `simp_all` do not prove `False`; `aesop` times out (no
  conclusion).

Not covered in Lean:
* the second conjunct with a nonzero `𝔪`-part: in every check above with `𝔲_y ≠ 0`
  (`check_gl2Data_properLevi`) the Levi algebra `𝔪` is abelian (`gl2_levi_lie_comm`), so the
  second conjunct is only tested at `Y = Y' = 0`;
* several rational regular nilpotent orbits of `𝔤_y` over one orbit of `𝔪_y`, and a non-central
  semisimple `y` with `𝔲_y ≠ 0`.

These are checked by hand only, on `G = GL₁ × GSpin(5)` (`W = 0`, `V = H² ⊥ ⟨ν⟩`) at the non-central
semisimple `y = (1, u₁u₂u₃u₄)`, where `u₁, …, u₄` is an orthogonal basis of `H²` with
`Q(u₁), …, Q(u₄) = 1, −1, 1, −1`: `y² = 1`, `y` acts by `−1` on `H²` and by `1` on `⟨ν⟩`, and
`G_y = GL₁ × GSpin(H²)` (split `GSpin(4)`, connected), whose rational regular nilpotent orbits are
indexed by `F^×/F^×²`. For the Siegel Levi (the flag `(Z)`, `Z ⊂ H²` a Lagrangian), `M_y = M` is not
abelian, `𝔲_y` is one-dimensional, and all `|F^×/F^×²|` regular orbits of `𝔤_y` are induced from the
single regular orbit of `𝔪_y`, with the second conjunct holding for nonzero `𝔪`-parts. For the flag
`(⟨e₁⟩)`, `e₁ ∈ H²` isotropic, `M_y` is a maximal torus, `𝔲_y` is two-dimensional, and each regular
orbit of `𝔤_y` meets `𝔲_y` in a nonempty open set that is not dense (the other square classes are
open in `𝔲_y`).
-/

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

open Module CliffordAlgebra Topology GSpinGGP GSpinGGP.Sanity GSpinGGP.AxiomRedTeam
open scoped Pointwise

namespace GSpinGGP.AxiomRedTeam.InducedOrbitCheck

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## Topology -/

theorem ambient_isModuleTopology {F : Type} [NontriviallyNormedField F] [PAdicField F]
    (d : GGPData F) : IsModuleTopology F d.ambient :=
  inferInstance

theorem ambient_not_discrete {F : Type} [NontriviallyNormedField F] [PAdicField F]
    (d : GGPData F) : ¬ DiscreteTopology d.ambient := by
  intro hdisc
  have h0 : IsOpen ({(0 : d.ambient)} : Set d.ambient) := isOpen_discrete _
  have h1 : IsOpen ((algebraMap F d.ambient) ⁻¹' {(0 : d.ambient)}) :=
    h0.preimage (IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F d.ambient))
  have heq : (algebraMap F d.ambient) ⁻¹' {(0 : d.ambient)} = {(0 : F)} := by
    ext x; simp
  rw [heq] at h1
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp h1 0 rfl
  obtain ⟨x, hx0, hxr⟩ := NormedField.exists_norm_lt F hr
  have hx : x ∈ Metric.ball (0 : F) r := by simpa [Metric.mem_ball, dist_eq_norm] using hxr
  have hx' : x = 0 := hsub hx
  rw [hx', norm_zero] at hx0
  exact lt_irrefl _ hx0

/-! ## Helper -/

theorem nat_iInf_le {ι : Type*} (f : ι → ℕ) (i : ι) : (⨅ j, f j) ≤ f i :=
  ciInf_le (OrderBot.bddBelow _) i

/-! ## (V) `M = G`: empty flags, any datum -/

theorem check_empty_flags {F : Type} [NontriviallyNormedField F] [PAdicField F]
    (d : GGPData F) (L : d.FlagLeviDatum) (hW : L.FW.len = 0) (hV : L.FV.len = 0)
    (y : d.ambientˣ)
    (O : NilOrbit (grpCentralizer d.G y) (lieCentralizer d.lie (y : d.ambient)))
    (hO : O ∈ NilReg _ _) :
    (∃ O₁ ∈ NilReg (grpCentralizer L.Mamb y) (lieCentralizer L.lie (y : d.ambient)),
      IsInducedFrom (lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient) : Set d.ambient)
        (Subtype.val '' nilOrbitSet O) (Subtype.val '' nilOrbitSet O₁)) ∧
    (∀ Y ∈ lieCentralizer L.lie (y : d.ambient), ∀ Y' ∈ lieCentralizer L.lie (y : d.ambient),
      ∀ N ∈ lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient),
      ∀ N' ∈ lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient),
      Y + N ∈ Subtype.val '' nilOrbitSet O → Y' + N' ∈ Subtype.val '' nilOrbitSet O →
      ∃ m ∈ grpCentralizer L.Mamb y, (m : d.ambient) * Y * ((m⁻¹ : d.ambientˣ) : d.ambient) = Y') := by
  have hM : L.Mamb = d.G := FlagLeviDatumCheck.Mamb_eq_of_len_eq_zero L hW hV
  have hL : L.lie = d.lie := FlagLeviDatumCheck.lie_eq_of_len_eq_zero L hW hV
  have hU : d.unipLie L.FW L.FV = ⊥ := d.unipLie_of_len_eq_zero hW hV
  have hUc : lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient) = ⊥ := by
    rw [hU]
    ext X
    simp only [mem_lieCentralizer, LieSubalgebra.mem_bot]
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [h, mul_zero, zero_mul]⟩⟩
  have hUcSet : (lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient) : Set d.ambient) = {0} := by
    rw [hUc]; ext X; simp
  rw [hUcSet]
  revert O hO
  rw [hM, hL]
  intro O hO
  refine ⟨⟨O, hO, (isInducedFrom_nilOrbit_zero_iff O O).2 rfl⟩, ?_⟩
  rintro Y _ Y' _ N hN N' hN' hYN hY'N'
  rw [hUc, LieSubalgebra.mem_bot] at hN hN'
  subst hN hN'
  rw [add_zero] at hYN hY'N'
  obtain ⟨Z, ⟨hn, hZ⟩, hZY⟩ := hYN
  obtain ⟨Z', ⟨hn', hZ'⟩, hZY'⟩ := hY'N'
  obtain ⟨m, hm, hmZ⟩ := Quotient.exact (hZ.trans hZ'.symm)
  exact ⟨m, hm, by rw [← hZY, ← hZY']; exact hmZ⟩

/-! ## (V) `toyD` over `ℚ_[2]` (residue characteristic `2`) -/

theorem check_toyD_q2 :
    let d := toyD (F := ℚ_[2])
    ∃ (L : d.FlagLeviDatum) (y : d.ambientˣ) (_ : y ∈ L.Mamb) (_ : IsSS ℚ_[2] (y : d.ambient))
      (O : NilOrbit (grpCentralizer d.G y) (lieCentralizer d.lie (y : d.ambient))),
      O ∈ NilReg _ _ ∧
      ((∃ O₁ ∈ NilReg (grpCentralizer L.Mamb y) (lieCentralizer L.lie (y : d.ambient)),
        IsInducedFrom (lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient) : Set d.ambient)
          (Subtype.val '' nilOrbitSet O) (Subtype.val '' nilOrbitSet O₁)) ∧
      (∀ Y ∈ lieCentralizer L.lie (y : d.ambient), ∀ Y' ∈ lieCentralizer L.lie (y : d.ambient),
        ∀ N ∈ lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient),
        ∀ N' ∈ lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient),
        Y + N ∈ Subtype.val '' nilOrbitSet O → Y' + N' ∈ Subtype.val '' nilOrbitSet O →
        ∃ m ∈ grpCentralizer L.Mamb y, (m : d.ambient) * Y * ((m⁻¹ : d.ambientˣ) : d.ambient) = Y')) := by
  intro d
  obtain ⟨L, hW, hV⟩ := d.exists_flagLeviDatum (emptyFlag d.QW) (emptyFlag d.QV)
  have h1M : (1 : d.ambientˣ) ∈ L.Mamb := L.Mamb.one_mem
  have h1ss : IsSS ℚ_[2] ((1 : d.ambientˣ) : d.ambient) := by
    unfold IsSS
    simp only [Units.val_one, LinearMap.mulLeft_one]
    exact Module.End.isSemisimple_id
  let O := zeroOrbit (F := ℚ_[2]) (grpCentralizer d.G (1 : d.ambientˣ))
    (lieCentralizer d.lie ((1 : d.ambientˣ) : d.ambient))
  have hO : O ∈ NilReg _ _ := by
    refine (mk_mem_nilReg_iff (fun g hg X hX => conj_mem_lieCentralizer d.conj_mem_lie_of_mem hg hX)
      ⟨0, zero_mem _, IsNilpotent.zero⟩).2 ⟨zero_mem _, IsNilpotent.zero, ?_⟩
    have hcomm : ∀ X ∈ lieCentralizer d.lie ((1 : d.ambientˣ) : d.ambient),
        lieCentralizer (lieCentralizer d.lie ((1 : d.ambientˣ) : d.ambient)) X =
          lieCentralizer d.lie ((1 : d.ambientˣ) : d.ambient) := by
      intro X _
      apply le_antisymm inf_le_left
      intro Z hZ
      exact mem_lieCentralizer.2 ⟨hZ, toyD_ambient_comm X Z⟩
    have : Nonempty ↥(lieCentralizer d.lie ((1 : d.ambientˣ) : d.ambient)) := ⟨⟨0, zero_mem _⟩⟩
    unfold lieRank
    have hall : ∀ X : ↥(lieCentralizer d.lie ((1 : d.ambientˣ) : d.ambient)),
        Module.finrank ℚ_[2] ↥(lieCentralizer (lieCentralizer d.lie ((1 : d.ambientˣ) : d.ambient))
          (X : d.ambient)) =
          Module.finrank ℚ_[2] ↥(lieCentralizer d.lie ((1 : d.ambientˣ) : d.ambient)) :=
      fun X => by rw [hcomm _ X.2]
    simp_rw [hall]
    rw [ciInf_const, hcomm 0 (zero_mem _)]
  exact ⟨L, 1, h1M, h1ss, O, hO,
    check_empty_flags d L (by rw [hW]; rfl) (by rw [hV]; rfl) 1 O hO⟩

/-! ## (V) `hypVData`: `V` a hyperbolic plane, nonempty flag -/

theorem check_hypVData {F : Type} [NontriviallyNormedField F] [PAdicField F] :
    let d := hypVData (F := F)
    ∃ (L : d.FlagLeviDatum), 0 < L.FV.len ∧
      ∃ (y : d.ambientˣ) (_ : y ∈ L.Mamb) (_ : IsSS F (y : d.ambient))
        (O : NilOrbit (grpCentralizer d.G y) (lieCentralizer d.lie (y : d.ambient))),
      O ∈ NilReg _ _ ∧
      ((∃ O₁ ∈ NilReg (grpCentralizer L.Mamb y) (lieCentralizer L.lie (y : d.ambient)),
        IsInducedFrom (lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient) : Set d.ambient)
          (Subtype.val '' nilOrbitSet O) (Subtype.val '' nilOrbitSet O₁)) ∧
      (∀ Y ∈ lieCentralizer L.lie (y : d.ambient), ∀ Y' ∈ lieCentralizer L.lie (y : d.ambient),
        ∀ N ∈ lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient),
        ∀ N' ∈ lieCentralizer (d.unipLie L.FW L.FV) (y : d.ambient),
        Y + N ∈ Subtype.val '' nilOrbitSet O → Y' + N' ∈ Subtype.val '' nilOrbitSet O →
        ∃ m ∈ grpCentralizer L.Mamb y, (m : d.ambient) * Y * ((m⁻¹ : d.ambientˣ) : d.ambient) = Y')) := by
  intro d
  obtain ⟨L, hlen, -, -, -⟩ := GGPData.hypV_aG_eq_top (F := F)
  have h1M : (1 : d.ambientˣ) ∈ L.toFlagLeviDatum.Mamb := L.toFlagLeviDatum.Mamb.one_mem
  have h1ss : IsSS F ((1 : d.ambientˣ) : d.ambient) := by
    unfold IsSS; simp only [Units.val_one, LinearMap.mulLeft_one]; exact Module.End.isSemisimple_id
  have h1W : finrank F (Fin d.m → F) = 1 := by
    change finrank F (Fin 1 → F) = 1; exact Module.finrank_fin_fun F
  have h2V : finrank F d.V = 2 := by
    change finrank F ((Fin 1 → F) × (Fin 1 → F)) = 2
    rw [Module.finrank_prod, Module.finrank_fin_fun]
  have hadW0 : ∀ X : CliffordAlgebra d.QW, X ∈ gspin d.QW → adV d.QW X = 0 := by
    intro X hX
    have hsk := bform_adV hX
    obtain ⟨b, hb⟩ : ∃ b : Fin d.m → F, b ≠ 0 :=
      ⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨0, Nat.zero_lt_one⟩)⟩
    have hbb : bform d.QW b b ≠ 0 := fun h0 => hb ((isNondeg_iff d.QW).1 d.nondeg b fun y => by
      obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one h1W hb y
      rw [map_smul, smul_eq_mul, h0, mul_zero])
    refine LinearMap.ext fun v => ?_
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one h1W hb v
    obtain ⟨k, hk⟩ := exists_smul_eq_of_finrank_eq_one h1W hb (adV d.QW X b)
    have h0 : bform d.QW (adV d.QW X b) b = 0 := by
      have h1 := hsk b b
      rw [bform_comm d.QW (adV d.QW X b) b] at h1
      rw [bform_comm]
      exact CharZero.eq_neg_self_iff.1 h1
    rw [← hk, map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
    rw [map_smul, ← hk, (mul_eq_zero.1 h0).resolve_right hbb, zero_smul, smul_zero,
      LinearMap.zero_apply]
  have hcomm_W : ∀ X Y : CliffordAlgebra d.QW, X ∈ gspin d.QW → Y ∈ gspin d.QW → X * Y = Y * X := by
    intro X Y hX _
    obtain ⟨r, rfl⟩ := eq_algebraMap_of_adV_eq_zero d.nondeg hX (hadW0 X hX)
    exact Algebra.commutes r Y
  have hcomm_V : ∀ X Y : CliffordAlgebra d.QV, X ∈ gspin d.QV → Y ∈ gspin d.QV → X * Y = Y * X := by
    intro X Y hX hY
    obtain ⟨e, he⟩ := exists_orthogonal_basis_fin_two d.QV h2V
    obtain ⟨a, b, rfl⟩ := exists_eq_smul_one_add_smul_of_even e he X (by rw [← even_toSubmodule]; exact hX.1)
    obtain ⟨c, d', rfl⟩ := exists_eq_smul_one_add_smul_of_even e he Y (by rw [← even_toSubmodule]; exact hY.1)
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one]
    module
  have hnil0 : ∀ Z ∈ d.lie, IsNilpotent Z → Z = 0 := by
    intro Z hZ hZn
    have hW0 : Z.1 = 0 := by
      obtain ⟨r, hr⟩ := eq_algebraMap_of_adV_eq_zero d.nondeg hZ.1 (hadW0 Z.1 hZ.1)
      have htr := cliffTrace_eq_zero_of_isNilpotent d.QW (show IsNilpotent Z.1 from hZn.map (RingHom.fst _ _))
      rw [hr, cliffTrace_algebraMap] at htr
      rw [hr, (mul_eq_zero.1 htr).resolve_right (cast_finrank_cliffordAlgebra_ne_zero d.QW), map_zero]
    have hV0 : Z.2 = 0 := by
      have had0 : adV d.QV Z.2 = 0 :=
        SingleBlock.eq_zero_of_finrank_le_two d.nondeg_QV h2V.le (bform_adV hZ.2)
          (isNilpotent_adV hZ.2 (show IsNilpotent Z.2 from hZn.map (RingHom.snd _ _)))
      obtain ⟨r, hr⟩ := eq_algebraMap_of_adV_eq_zero d.nondeg_QV hZ.2 had0
      have htr := cliffTrace_eq_zero_of_isNilpotent d.QV (show IsNilpotent Z.2 from hZn.map (RingHom.snd _ _))
      rw [hr, cliffTrace_algebraMap] at htr
      rw [hr, (mul_eq_zero.1 htr).resolve_right (cast_finrank_cliffordAlgebra_ne_zero d.QV), map_zero]
    exact Prod.ext hW0 hV0
  have hUnip0 : (lieCentralizer (d.unipLie L.FW L.FV) ((1 : d.ambientˣ) : d.ambient) : Set d.ambient) = {0} := by
    ext Z
    simp only [SetLike.mem_coe, mem_lieCentralizer, Set.mem_singleton_iff]
    refine ⟨fun h => hnil0 Z (d.parabolicLie_le_lie (d.unipLie_le_parabolicLie h.1))
      (d.isNilpotent_of_mem_unipLie h.1), fun h => h ▸ ⟨zero_mem _, by simp⟩⟩
  let O := zeroOrbit (F := F) (grpCentralizer d.G (1 : d.ambientˣ))
    (lieCentralizer d.lie ((1 : d.ambientˣ) : d.ambient))
  let O₁ := zeroOrbit (F := F) (grpCentralizer L.toFlagLeviDatum.Mamb (1 : d.ambientˣ))
    (lieCentralizer L.toFlagLeviDatum.lie ((1 : d.ambientˣ) : d.ambient))
  have hOset : Subtype.val '' nilOrbitSet O = {0} := by
    ext Z
    constructor
    · rintro ⟨W, ⟨hWn, -⟩, rfl⟩
      exact hnil0 W.1 (mem_lieCentralizer.1 W.2).1 hWn
    · rintro rfl
      exact ⟨0, ⟨IsNilpotent.zero, rfl⟩, rfl⟩
  have hO₁set : Subtype.val '' nilOrbitSet O₁ = {0} := by
    ext Z
    constructor
    · rintro ⟨W, ⟨hWn, -⟩, rfl⟩
      exact hnil0 W.1 (L.toFlagLeviDatum.lie_le (mem_lieCentralizer.1 W.2).1) hWn
    · rintro rfl
      exact ⟨0, ⟨IsNilpotent.zero, rfl⟩, rfl⟩
  have hcomm_sub : ∀ (𝔥 : LieSubalgebra F d.ambient), 𝔥 ≤ d.lie →
      ∀ X ∈ 𝔥, lieCentralizer 𝔥 X = 𝔥 := fun 𝔥 hle X hX =>
    le_antisymm inf_le_left fun Z hZ => mem_lieCentralizer.2 ⟨hZ,
      Prod.ext (hcomm_W _ _ (hle hX).1 (hle hZ).1) (hcomm_V _ _ (hle hX).2 (hle hZ).2)⟩
  have hnilReg_zero : ∀ (H : Subgroup d.ambientˣ) (𝔥 : LieSubalgebra F d.ambient),
      (∀ g ∈ H, ∀ Y ∈ 𝔥, (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈ 𝔥) → 𝔥 ≤ d.lie →
      zeroOrbit (F := F) H 𝔥 ∈ NilReg H 𝔥 := by
    intro H 𝔥 hH hle
    refine (mk_mem_nilReg_iff hH ⟨0, zero_mem _, IsNilpotent.zero⟩).2 ⟨zero_mem _, IsNilpotent.zero, ?_⟩
    have : Nonempty ↥𝔥 := ⟨⟨0, zero_mem _⟩⟩
    unfold lieRank
    have hall : ∀ X : ↥𝔥, finrank F ↥(lieCentralizer 𝔥 (X : d.ambient)) = finrank F ↥𝔥 :=
      fun X => by rw [hcomm_sub 𝔥 hle _ X.2]
    simp_rw [hall]
    rw [ciInf_const, hcomm_sub 𝔥 hle 0 (zero_mem _)]
  have hO : O ∈ NilReg _ _ := hnilReg_zero _ _
    (fun g hg X hX => conj_mem_lieCentralizer d.conj_mem_lie_of_mem hg hX) inf_le_left
  have hO₁ : O₁ ∈ NilReg _ _ := hnilReg_zero _ _
    (fun g hg X hX => conj_mem_lieCentralizer (fun k hk _ hY => L.toFlagLeviDatum.conj_mem_lie hk hY) hg hX)
    (inf_le_left.trans L.toFlagLeviDatum.lie_le)
  refine ⟨L.toFlagLeviDatum, hlen, 1, h1M, h1ss, O, hO, ?_, ?_⟩
  · refine ⟨O₁, hO₁, ?_⟩
    rw [hUnip0, hOset, hO₁set]
    exact isInducedFrom_zero_self (Set.singleton_nonempty 0)
  · rintro Y _ Y' _ N hN N' hN' hYN hY'N'
    have hN0 : N = 0 := by
      have : N ∈ (lieCentralizer (d.unipLie L.FW L.FV) ((1 : d.ambientˣ) : d.ambient) : Set d.ambient) := hN
      rwa [hUnip0, Set.mem_singleton_iff] at this
    have hN'0 : N' = 0 := by
      have : N' ∈ (lieCentralizer (d.unipLie L.FW L.FV) ((1 : d.ambientˣ) : d.ambient) : Set d.ambient) := hN'
      rwa [hUnip0, Set.mem_singleton_iff] at this
    rw [hN0, add_zero, hOset, Set.mem_singleton_iff] at hYN
    rw [hN'0, add_zero, hOset, Set.mem_singleton_iff] at hY'N'
    rw [hYN, hY'N']
    exact ⟨1, Subgroup.one_mem _, by simp⟩

/-! ## (V) `gl2Data` with the torus Levi `gl2Levi`: a nonzero regular orbit -/

section GL2ProperLevi

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

local notation "𝔾" => (GGPData.gl2Data (F := F))
local notation "𝐟" => (GGPData.gl2Basis (F := F))
local notation "𝕃" => (GGPData.gl2Levi (F := F))

/-- The nonzero regular nilpotent element `E₀ = ι(½ z₁) ι(z₀)` of `gspin(V)` for `gl2Data`. -/
noncomputable def gl2E0 : CliffordAlgebra (𝔾).QV :=
  ι (𝔾).QV (𝐟 2) * ι (𝔾).QV (𝐟 1)

theorem gl2_polar_f1_f2 : QuadraticMap.polar (𝔾).QV (𝐟 1) (𝐟 2) = 0 := by
  rw [GGPData.gl2_polar]; simp

theorem gl2_polar_f2_f1 : QuadraticMap.polar (𝔾).QV (𝐟 2) (𝐟 1) = 0 := by
  rw [GGPData.gl2_polar]; simp

theorem gl2_polar_f1_f0 : QuadraticMap.polar (𝔾).QV (𝐟 1) (𝐟 0) = 0 := by
  rw [GGPData.gl2_polar]; simp

theorem gl2_polar_f1_f1 : QuadraticMap.polar (𝔾).QV (𝐟 1) (𝐟 1) = 2 := by
  rw [GGPData.gl2_polar]; simp

theorem gl2_polar_f0_f2 : QuadraticMap.polar (𝔾).QV (𝐟 0) (𝐟 2) = 1 := by
  rw [GGPData.gl2_polar]; simp

theorem gl2E0_mem_gspin : gl2E0 (F := F) ∈ gspin (𝔾).QV :=
  ι_mul_ι_mem_gspin _ _ _

theorem gl2E0_sq : gl2E0 (F := F) * gl2E0 = 0 := by
  have h12 : ι (𝔾).QV (𝐟 1) * ι (𝔾).QV (𝐟 2) = -(ι (𝔾).QV (𝐟 2) * ι (𝔾).QV (𝐟 1)) := by
    have h := ι_mul_ι_add_swap (Q := (𝔾).QV) (𝐟 1) (𝐟 2)
    rw [gl2_polar_f1_f2, map_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  calc gl2E0 * gl2E0
      = ι (𝔾).QV (𝐟 2) * (ι (𝔾).QV (𝐟 1) * ι (𝔾).QV (𝐟 2)) * ι (𝔾).QV (𝐟 1) := by
        simp only [gl2E0, mul_assoc]
    _ = -((ι (𝔾).QV (𝐟 2) * ι (𝔾).QV (𝐟 2)) * (ι (𝔾).QV (𝐟 1) * ι (𝔾).QV (𝐟 1))) := by
        rw [h12]; noncomm_ring
    _ = 0 := by rw [GGPData.gl2_sq_f2, zero_mul, neg_zero]

theorem gl2E0_isNilpotent : IsNilpotent (gl2E0 (F := F)) :=
  ⟨2, by rw [pow_two]; exact gl2E0_sq⟩

theorem gl2E0_adV_f2 : adV (𝔾).QV (gl2E0 (F := F)) (𝐟 2) = 0 := by
  rw [gl2E0, adV_ι_mul_ι, gl2_polar_f1_f2, GGPData.gl2_polar]
  simp

theorem gl2E0_adV_f1 : adV (𝔾).QV (gl2E0 (F := F)) (𝐟 1) = (2 : F) • 𝐟 2 := by
  rw [gl2E0, adV_ι_mul_ι, gl2_polar_f1_f1, gl2_polar_f2_f1]
  simp

theorem gl2E0_adV_f0 : adV (𝔾).QV (gl2E0 (F := F)) (𝐟 0) = -(𝐟 1) := by
  rw [gl2E0, adV_ι_mul_ι, gl2_polar_f1_f0, GGPData.gl2_polar_f2_f0]
  simp

theorem gl2E0_ne_zero : gl2E0 (F := F) ≠ 0 := by
  intro h
  have := gl2E0_adV_f0 (F := F)
  rw [h, map_zero, LinearMap.zero_apply] at this
  exact 𝐟.ne_zero 1 (neg_eq_zero.1 this.symm)

theorem gl2_f2_mem_flagWt : 𝐟 2 ∈ flagWt (𝕃).FV 1 := by
  rw [GGPData.gl2Basis_eq]
  exact Submodule.smul_mem _ _ ((𝕃).hsV.mem (Sum.inr 2))

theorem gl2_f1_mem_flagWt : 𝐟 1 ∈ flagWt (𝕃).FV 0 := by
  rw [GGPData.gl2Basis_eq]
  exact Submodule.smul_mem _ _ ((𝕃).hsV.mem (Sum.inr 1))

theorem gl2E0_mem_flagUnipLie : gl2E0 (F := F) ∈ flagUnipLie (𝔾).QV (𝕃).FV := by
  have h12 : ι (𝔾).QV (𝐟 1) * ι (𝔾).QV (𝐟 2) = -(ι (𝔾).QV (𝐟 2) * ι (𝔾).QV (𝐟 1)) := by
    have h := ι_mul_ι_add_swap (Q := (𝔾).QV) (𝐟 1) (𝐟 2)
    rw [gl2_polar_f1_f2, RingHom.map_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hcomm : ι (𝔾).QV (𝐟 2) * ι (𝔾).QV (𝐟 1) - ι (𝔾).QV (𝐟 1) * ι (𝔾).QV (𝐟 2) =
      (2 : F) • gl2E0 (F := F) := by
    rw [h12, sub_neg_eq_add, ← two_smul F]; rfl
  have hmem := commutator_ι_mem_flagUnipLie (Q := (𝔾).QV) gl2_f2_mem_flagWt gl2_f1_mem_flagWt
  rw [hcomm] at hmem
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  simpa [h2] using (flagUnipLie (𝔾).QV (𝕃).FV).smul_mem (2 : F)⁻¹ hmem

/-- Conjugation by `gl2Torus c` scales `gl2E0` by `c⁻¹`. -/
theorem gl2Torus_conj_gl2E0 (c : Fˣ) :
    ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) *
      gl2E0 (F := F) *
      (((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ)⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) :
        CliffordAlgebra (𝔾).QV) =
      ((c : F)⁻¹) • gl2E0 (F := F) := by
  have hinv : (((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ)⁻¹ :
      (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) =
      1 + ((c : F)⁻¹ - 1) • GGPData.gl2E := by
    have hmul : ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) *
        (1 + ((c : F)⁻¹ - 1) • GGPData.gl2E) = 1 := by
      rw [GGPData.gl2Torus_val]
      have he := GGPData.gl2E_mul_self (F := F)
      have hc : (c : F) ≠ 0 := c.ne_zero
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
        smul_smul, he]
      have hcoef : ((c : F) - 1) + (((c : F)⁻¹ - 1) + ((c : F)⁻¹ - 1) * ((c : F) - 1)) = 0 := by
        have hci := mul_inv_cancel₀ hc
        linear_combination hci
      calc (1 : CliffordAlgebra (𝔾).QV) + ((c : F) - 1) • GGPData.gl2E +
            (((c : F)⁻¹ - 1) • GGPData.gl2E + (((c : F)⁻¹ - 1) * ((c : F) - 1)) • GGPData.gl2E)
          = (1 : CliffordAlgebra (𝔾).QV) +
              (((c : F) - 1) + (((c : F)⁻¹ - 1) + ((c : F)⁻¹ - 1) * ((c : F) - 1))) • GGPData.gl2E := by
            simp only [add_smul, add_assoc]
        _ = 1 := by rw [hcoef, zero_smul, add_zero]
    have := congrArg (fun z => (((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ)⁻¹ :
      (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) * z) hmul
    simpa [← mul_assoc] using this.symm
  have heE0 : GGPData.gl2E (F := F) * gl2E0 = 0 := by
    simp only [GGPData.gl2E, gl2E0, mul_assoc]
    rw [← mul_assoc (ι (𝔾).QV (𝐟 2)) (ι (𝔾).QV (𝐟 2)), GGPData.gl2_sq_f2, zero_mul, mul_zero]
  have hE0e : gl2E0 (F := F) * GGPData.gl2E = gl2E0 := by
    have h10 : ι (𝔾).QV (𝐟 1) * ι (𝔾).QV (𝐟 0) = -(ι (𝔾).QV (𝐟 0) * ι (𝔾).QV (𝐟 1)) := by
      have h := ι_mul_ι_add_swap (Q := (𝔾).QV) (𝐟 1) (𝐟 0)
      rw [gl2_polar_f1_f0, RingHom.map_zero] at h
      exact eq_neg_of_add_eq_zero_left h
    have h12 : ι (𝔾).QV (𝐟 1) * ι (𝔾).QV (𝐟 2) = -(ι (𝔾).QV (𝐟 2) * ι (𝔾).QV (𝐟 1)) := by
      have h := ι_mul_ι_add_swap (Q := (𝔾).QV) (𝐟 1) (𝐟 2)
      rw [gl2_polar_f1_f2, RingHom.map_zero] at h
      exact eq_neg_of_add_eq_zero_left h
    calc gl2E0 * GGPData.gl2E
        = ι (𝔾).QV (𝐟 2) * (ι (𝔾).QV (𝐟 1) * ι (𝔾).QV (𝐟 0)) * ι (𝔾).QV (𝐟 2) := by
          simp only [gl2E0, GGPData.gl2E, mul_assoc]
      _ = -(ι (𝔾).QV (𝐟 2) * ι (𝔾).QV (𝐟 0) * (ι (𝔾).QV (𝐟 1) * ι (𝔾).QV (𝐟 2))) := by
          rw [h10]; noncomm_ring
      _ = (ι (𝔾).QV (𝐟 2) * ι (𝔾).QV (𝐟 0)) * (ι (𝔾).QV (𝐟 2) * ι (𝔾).QV (𝐟 1)) := by
          rw [h12]; noncomm_ring
      _ = (1 - GGPData.gl2E) * gl2E0 := by rw [GGPData.gl2_swap]; rfl
      _ = gl2E0 := by rw [sub_mul, one_mul, heE0, sub_zero]
  rw [GGPData.gl2Torus_val, hinv]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, heE0, hE0e,
    smul_zero, add_zero]
  module

/-- Every element of `flagUnipLie (𝔾).QV (𝕃).FV` is a scalar multiple of `gl2E0`. -/
theorem mem_gl2_flagUnipLie_iff {X : CliffordAlgebra (𝔾).QV} :
    X ∈ flagUnipLie (𝔾).QV (𝕃).FV ↔ ∃ a : F, X = a • gl2E0 := by
  refine ⟨fun hX => ?_, ?_⟩
  · -- Compute `adV X` on `𝐟 2, 𝐟 1, 𝐟 0`: raising `flagWt` forces `adV X (𝐟 2) = 0`,
    -- `adV X (𝐟 1) = c • 𝐟 2`, and skewness determines `adV X (𝐟 0)`.
    have hpol : ∀ u w, QuadraticMap.polar (𝔾).QV (adV (𝔾).QV X u) w =
        -QuadraticMap.polar (𝔾).QV u (adV (𝔾).QV X w) := by
      intro u w
      have h := bform_adV hX.1.1 u w
      rw [polar_eq_two_mul_bform, polar_eq_two_mul_bform]
      linear_combination 2 * h
    have hraise2 : adV (𝔾).QV X (𝐟 2) = 0 := by
      have h := hX.2 1 (𝐟 2) gl2_f2_mem_flagWt
      rw [(𝕃).FV.flagWt_eq_bot (by simp [GGPData.gl2Levi, GGPData.flag])] at h
      exact (Submodule.mem_bot F).1 h
    have hraise1 : adV (𝔾).QV X (𝐟 1) ∈ flagWt (𝕃).FV 1 := hX.2 0 (𝐟 1) gl2_f1_mem_flagWt
    have hraise1_repr : ∀ v : (𝔾).V, v ∈ flagWt (𝕃).FV 1 →
        𝐟.repr v 0 = 0 ∧ 𝐟.repr v 1 = 0 := by
      intro v hv
      rw [(𝕃).hsV.mem_flagWt_iff] at hv
      have h0 : (𝔾).stdBasis.repr v (Sum.inr 0) = 0 :=
        hv (Sum.inr 0) (by change (𝔾).stdWt (Sum.inr 0) < 1; simp [GGPData.stdWt])
      have h1 : (𝔾).stdBasis.repr v (Sum.inr 1) = 0 :=
        hv (Sum.inr 1) (by change (𝔾).stdWt (Sum.inr 1) < 1; simp [GGPData.stdWt])
      have hfv : v = 𝐟.repr v 0 • (𝔾).stdBasis (Sum.inr 0) +
          𝐟.repr v 1 • (𝔾).stdBasis (Sum.inr 1) +
          (𝐟.repr v 2 * (2 : F)⁻¹) • (𝔾).stdBasis (Sum.inr 2) := by
        have hsum := (𝐟.sum_repr v).symm
        rw [Fin.sum_univ_three] at hsum
        conv_lhs => rw [hsum]
        simp only [GGPData.gl2Basis_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, one_smul, smul_smul, add_assoc]
      have r0 : 𝐟.repr v 0 = (𝔾).stdBasis.repr v (Sum.inr 0) := by
        conv_rhs => rw [hfv]
        simp [Finsupp.single_apply]
        intro h; exact absurd (congrArg Fin.val h) (by simp)
      have r1 : 𝐟.repr v 1 = (𝔾).stdBasis.repr v (Sum.inr 1) := by
        conv_rhs => rw [hfv]
        simp [Finsupp.single_apply]
        intro h; exact absurd (congrArg Fin.val h) (by simp)
      exact ⟨r0.trans h0, r1.trans h1⟩
    have hraise1_01 := hraise1_repr _ hraise1
    set c := 𝐟.repr (adV (𝔾).QV X (𝐟 1)) 2
    have had1 : adV (𝔾).QV X (𝐟 1) = c • 𝐟 2 := by
      refine 𝐟.ext_elem fun j => ?_
      fin_cases j <;> simp [hraise1_01.1, hraise1_01.2, c]
    have h00 : 𝐟.repr (adV (𝔾).QV X (𝐟 0)) 2 = 0 := by
      have h := hpol (𝐟 0) (𝐟 0)
      rw [GGPData.gl2_polar, GGPData.gl2_polar] at h
      simp only [Basis.repr_self, Finsupp.single_apply, Fin.isValue, ite_true,
        Fin.reduceEq, ite_false, mul_zero, zero_mul, add_zero, zero_add, one_mul] at h
      exact CharZero.eq_neg_self_iff.1 h
    have h02 : 𝐟.repr (adV (𝔾).QV X (𝐟 0)) 0 = 0 := by
      have h := hpol (𝐟 0) (𝐟 2)
      rw [hraise2, QuadraticMap.polar_zero_right, neg_zero, GGPData.gl2_polar] at h
      simpa using h
    have h01 : 2 * 𝐟.repr (adV (𝔾).QV X (𝐟 0)) 1 = -c := by
      have h := hpol (𝐟 0) (𝐟 1)
      rw [had1, GGPData.gl2_polar, GGPData.gl2_polar] at h
      simpa [mul_comm] using h
    have had0 : adV (𝔾).QV X (𝐟 0) = (-(c / 2)) • 𝐟 1 := by
      refine 𝐟.ext_elem fun j => ?_
      fin_cases j
      · simp [h02]
      · simp only [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
          Fin.mk_one, ite_true, smul_eq_mul, mul_one]
        have h2 : (2 : F) ≠ 0 := two_ne_zero
        exact mul_left_cancel₀ h2 (by
          change 2 * 𝐟.repr (adV (𝔾).QV X (𝐟 0)) 1 = 2 * -(c / 2)
          rw [h01, mul_neg, mul_div_cancel₀ _ h2])
      · simp [h00]
    refine ⟨c / 2, ?_⟩
    have had_eq : adV (𝔾).QV (X - (c / 2) • gl2E0) = 0 := by
      refine 𝐟.ext fun j => ?_
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        sub_eq_zero]
      fin_cases j
      · change adV (𝔾).QV X (𝐟 0) = (c / 2) • adV (𝔾).QV gl2E0 (𝐟 0)
        rw [had0, gl2E0_adV_f0, smul_neg, neg_smul]
      · change adV (𝔾).QV X (𝐟 1) = (c / 2) • adV (𝔾).QV gl2E0 (𝐟 1)
        rw [had1, gl2E0_adV_f1, smul_smul, div_mul_cancel₀ _ two_ne_zero]
      · change adV (𝔾).QV X (𝐟 2) = (c / 2) • adV (𝔾).QV gl2E0 (𝐟 2)
        rw [hraise2, gl2E0_adV_f2, smul_zero]
    have hsub_mem : X - (c / 2) • gl2E0 ∈ flagUnipLie (𝔾).QV (𝕃).FV :=
      sub_mem hX ((flagUnipLie (𝔾).QV (𝕃).FV).smul_mem _ gl2E0_mem_flagUnipLie)
    exact sub_eq_zero.1 (eq_zero_of_adV_eq_zero_of_cliffTrace (𝔾).nondeg_QV hsub_mem.1.1 had_eq
      hsub_mem.1.2)
  · rintro ⟨a, rfl⟩
    exact (flagUnipLie (𝔾).QV (𝕃).FV).smul_mem a gl2E0_mem_flagUnipLie

/-- Every element of `flagLeviLie (𝔾).QV (𝔾).stdBasis (𝔾).stdWt` acts diagonally on `𝐟`. -/
theorem gl2_flagLeviLie_diag {Y : CliffordAlgebra (𝔾).QV}
    (hY : Y ∈ flagLeviLie (𝔾).QV (𝔾).stdBasis (𝔾).stdWt) (i : Fin 3) :
    adV (𝔾).QV Y (𝐟 i) = 𝐟.repr (adV (𝔾).QV Y (𝐟 i)) i • 𝐟 i := by
  have hwt : wtProj (𝔾).stdBasis (𝔾).stdWt ((𝔾).stdWt (Sum.inr i))
      (adV (𝔾).QV Y ((𝔾).stdBasis (Sum.inr i))) = adV (𝔾).QV Y ((𝔾).stdBasis (Sum.inr i)) := by
    have h := congr($(hY.2 ((𝔾).stdWt (Sum.inr i))) ((𝔾).stdBasis (Sum.inr i)))
    simp only [LinearMap.comp_apply, wtProj_basis] at h
    exact h.symm
  set lam := (𝔾).stdBasis.repr (adV (𝔾).QV Y ((𝔾).stdBasis (Sum.inr i))) (Sum.inr i)
  have hdiag_std : adV (𝔾).QV Y ((𝔾).stdBasis (Sum.inr i)) = lam • (𝔾).stdBasis (Sum.inr i) := by
    refine (𝔾).stdBasis.ext_elem fun j => ?_
    conv_lhs => rw [← hwt]
    rw [repr_wtProj, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul]
    by_cases hij : j = Sum.inr i
    · subst hij; simp [lam]
    · have hne : (𝔾).stdWt j ≠ (𝔾).stdWt (Sum.inr i) :=
        fun h => hij (GGPData.gl2_stdWt_injective h)
      have hij' : Sum.inr i ≠ j := Ne.symm hij
      simp [hne, hij, hij']
  -- Transfer from `stdBasis (Sum.inr i)` to `𝐟 i` (a nonzero scalar multiple)
  have hscale : ∀ k : Fin 3, ∃ u : F, u ≠ 0 ∧ 𝐟 k = u • (𝔾).stdBasis (Sum.inr k) := fun k => by
    rw [GGPData.gl2Basis_eq]
    fin_cases k
    · exact ⟨1, one_ne_zero, rfl⟩
    · exact ⟨1, one_ne_zero, rfl⟩
    · exact ⟨(2 : F)⁻¹, inv_ne_zero two_ne_zero, rfl⟩
  obtain ⟨u, _, hfu⟩ := hscale i
  have hmul : adV (𝔾).QV Y (𝐟 i) = lam • 𝐟 i := by
    rw [hfu, map_smul, hdiag_std, smul_comm]
  simp [hmul]

/-- Every skew-symmetric diagonal map in `𝐟` vanishes on `𝐟 1` and has opposite entries on `𝐟 0, 𝐟 2`. -/
theorem gl2_flagLeviLie_diag_vals {Y : CliffordAlgebra (𝔾).QV}
    (hY : Y ∈ flagLeviLie (𝔾).QV (𝔾).stdBasis (𝔾).stdWt) :
    𝐟.repr (adV (𝔾).QV Y (𝐟 1)) 1 = 0 ∧
      𝐟.repr (adV (𝔾).QV Y (𝐟 0)) 0 = -𝐟.repr (adV (𝔾).QV Y (𝐟 2)) 2 := by
  have hpol : ∀ u w, QuadraticMap.polar (𝔾).QV (adV (𝔾).QV Y u) w =
      -QuadraticMap.polar (𝔾).QV u (adV (𝔾).QV Y w) := by
    intro u w
    have h := bform_adV hY.1 u w
    rw [polar_eq_two_mul_bform, polar_eq_two_mul_bform]
    linear_combination 2 * h
  refine ⟨?_, ?_⟩
  · have h := hpol (𝐟 1) (𝐟 1)
    rw [gl2_flagLeviLie_diag hY 1, GGPData.gl2_polar, GGPData.gl2_polar] at h
    simp only [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      Fin.isValue, Fin.reduceEq, ite_false, ite_true, smul_eq_mul, mul_one, one_mul, mul_zero,
      add_zero, zero_add] at h
    have h2 : (2 : F) ≠ 0 := two_ne_zero
    have h' : 2 * 𝐟.repr (adV (𝔾).QV Y (𝐟 1)) 1 = -(2 * 𝐟.repr (adV (𝔾).QV Y (𝐟 1)) 1) := h
    have := CharZero.eq_neg_self_iff.1 h'
    exact (mul_eq_zero.1 this).resolve_left h2
  · have h := hpol (𝐟 0) (𝐟 2)
    rw [gl2_flagLeviLie_diag hY 0, gl2_flagLeviLie_diag hY 2, GGPData.gl2_polar,
      GGPData.gl2_polar] at h
    simpa using h

/-- `gl2Levi.lie` is abelian. -/
theorem gl2_levi_lie_comm {X Y : (𝔾).ambient}
    (hX : X ∈ (𝕃).toFlagLeviDatum.lie) (hY : Y ∈ (𝕃).toFlagLeviDatum.lie) :
    X * Y = Y * X :=
  Prod.ext (toyData_cliffW_comm (K := F) X.1 Y.1).eq
    (commute_of_adV_commute (𝔾).nondeg_QV hX.2.1 hY.2.1
      (GGPData.gl2_diag_commute (fun i => ⟨_, gl2_flagLeviLie_diag hX.2 i⟩)
        (fun i => ⟨_, gl2_flagLeviLie_diag hY.2 i⟩)))

/-- If `Y ∈ L.lie`, `N ∈ 𝔲`, and `Y + N` is nilpotent, then `Y = 0`. -/
theorem gl2_levi_part_eq_zero_of_isNilpotent_add {Y N : (𝔾).ambient}
    (hY : Y ∈ (𝕃).toFlagLeviDatum.lie) (hN : N ∈ (𝔾).unipLie (𝕃).FW (𝕃).FV)
    (hn : IsNilpotent (Y + N)) : Y = 0 := by
  have hNW : N.1 = 0 := by
    have h0 : flagUnipLie (𝔾).QW (𝕃).FW = ⊥ := flagUnipLie_of_len_eq_zero (𝔾).nondeg rfl
    have hmem : N.1 ∈ (⊥ : LieSubalgebra F _) := h0 ▸ hN.1
    rwa [LieSubalgebra.mem_bot] at hmem
  have hY1 : Y.1 = 0 := by
    have h1n : IsNilpotent Y.1 := by
      have h' : IsNilpotent (Y.1 + N.1) := hn.map (RingHom.fst _ _)
      simpa [hNW] using h'
    obtain ⟨r, hr⟩ := eq_algebraMap_of_adV_eq_zero (𝔾).nondeg hY.1.1
      (LinearMap.ext fun v => Subsingleton.elim _ _)
    have htr := cliffTrace_eq_zero_of_isNilpotent (𝔾).QW h1n
    rw [hr, cliffTrace_algebraMap] at htr
    rw [hr, (mul_eq_zero.1 htr).resolve_right (cast_finrank_cliffordAlgebra_ne_zero (𝔾).QW),
      map_zero]
  have hY2 : Y.2 = 0 := by
    obtain ⟨a, ha⟩ := mem_gl2_flagUnipLie_iff.1 hN.2
    have hYN_g : Y.2 + N.2 ∈ gspin (𝔾).QV := add_mem hY.2.1 hN.2.1.1
    have hYN_n : IsNilpotent (adV (𝔾).QV (Y.2 + N.2)) :=
      isNilpotent_adV hYN_g (show IsNilpotent (Y.2 + N.2) from hn.map (RingHom.snd _ _))
    set d2 := 𝐟.repr (adV (𝔾).QV Y.2 (𝐟 2)) 2
    have hf2_eig : adV (𝔾).QV (Y.2 + N.2) (𝐟 2) = d2 • 𝐟 2 := by
      rw [map_add, LinearMap.add_apply, ha, map_smul, LinearMap.smul_apply, gl2E0_adV_f2,
        smul_zero, add_zero]
      exact gl2_flagLeviLie_diag hY.2 2
    have hpow : ∀ k : ℕ, (adV (𝔾).QV (Y.2 + N.2) ^ k) (𝐟 2) = d2 ^ k • 𝐟 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hf2_eig, smul_smul, pow_succ]
    obtain ⟨k, hk⟩ := hYN_n
    have hd2k : d2 ^ k • 𝐟 2 = 0 := by rw [← hpow k, hk, LinearMap.zero_apply]
    have hd2 : d2 = 0 := eq_zero_of_pow_eq_zero ((smul_eq_zero.1 hd2k).resolve_right (𝐟.ne_zero 2))
    have hvals := gl2_flagLeviLie_diag_vals hY.2
    have hadY0 : adV (𝔾).QV Y.2 = 0 := by
      refine 𝐟.ext fun j => ?_
      rw [gl2_flagLeviLie_diag hY.2 j, LinearMap.zero_apply]
      fin_cases j
      · change 𝐟.repr (adV (𝔾).QV Y.2 (𝐟 0)) 0 • 𝐟 0 = 0
        rw [hvals.2]
        change (-d2) • 𝐟 0 = 0
        rw [hd2, neg_zero, zero_smul]
      · change 𝐟.repr (adV (𝔾).QV Y.2 (𝐟 1)) 1 • 𝐟 1 = 0
        rw [hvals.1, zero_smul]
      · change d2 • 𝐟 2 = 0
        rw [hd2, zero_smul]
    obtain ⟨r, hr⟩ := eq_algebraMap_of_adV_eq_zero (𝔾).nondeg_QV hY.2.1 hadY0
    have htrYN := cliffTrace_eq_zero_of_isNilpotent (𝔾).QV
      (show IsNilpotent (Y.2 + N.2) from hn.map (RingHom.snd _ _))
    rw [cliffTrace_add, hN.2.1.2, add_zero, hr, cliffTrace_algebraMap] at htrYN
    rw [hr, (mul_eq_zero.1 htrYN).resolve_right (cast_finrank_cliffordAlgebra_ne_zero (𝔾).QV),
      map_zero]
  exact Prod.ext hY1 hY2

/-- Every element of `lieCentralizer (gspin (𝔾).QV) gl2E0` is in `span {1, gl2E0}` (dim 2). -/
theorem gl2_cent_gl2E0_eq_span {Z : CliffordAlgebra (𝔾).QV}
    (hZ : Z ∈ lieCentralizer (gspin (𝔾).QV) (gl2E0 (F := F))) :
    ∃ r a : F, Z = algebraMap F _ r + a • gl2E0 := by
  obtain ⟨hZg, hZc⟩ := mem_lieCentralizer.1 hZ
  have had_comm : adV (𝔾).QV (gl2E0 (F := F)) * adV (𝔾).QV Z =
      adV (𝔾).QV Z * adV (𝔾).QV (gl2E0 (F := F)) :=
    adV_commute_of_commute gl2E0_mem_gspin hZg hZc.symm
  have hcomm_at : ∀ v, adV (𝔾).QV gl2E0 (adV (𝔾).QV Z v) = adV (𝔾).QV Z (adV (𝔾).QV gl2E0 v) :=
    fun v => LinearMap.congr_fun had_comm v
  have hpol : ∀ u w, QuadraticMap.polar (𝔾).QV (adV (𝔾).QV Z u) w =
      -QuadraticMap.polar (𝔾).QV u (adV (𝔾).QV Z w) := by
    intro u w
    have h := bform_adV hZg u w
    rw [polar_eq_two_mul_bform, polar_eq_two_mul_bform]
    linear_combination 2 * h
  -- Commuting with `adV gl2E0` on `𝐟 2`: `adV gl2E0 (adV Z (𝐟 2)) = 0` ⇒ `adV Z (𝐟 2) = λ • 𝐟 2`.
  have hker : ∀ v, adV (𝔾).QV (gl2E0 (F := F)) v = 0 →
      𝐟.repr v 0 = 0 ∧ 𝐟.repr v 1 = 0 := by
    intro v hv
    have hv' : v = 𝐟.repr v 0 • 𝐟 0 + 𝐟.repr v 1 • 𝐟 1 + 𝐟.repr v 2 • 𝐟 2 := by
      have := (𝐟.sum_repr v).symm
      rw [Fin.sum_univ_three] at this
      simpa [add_assoc] using this
    have hstep : adV (𝔾).QV (gl2E0 (F := F)) v =
        -(𝐟.repr v 0) • 𝐟 1 + (2 * 𝐟.repr v 1) • 𝐟 2 := by
      conv_lhs => rw [hv']
      simp only [map_add, map_smul, gl2E0_adV_f0, gl2E0_adV_f1, gl2E0_adV_f2, smul_zero, add_zero,
        smul_neg, neg_smul, smul_smul, mul_comm]
    rw [hv] at hstep
    have r1 := congrArg (fun w => 𝐟.repr w 1) hstep
    have r2 := congrArg (fun w => 𝐟.repr w 2) hstep
    simp only [map_zero, map_add, map_smul, Finsupp.zero_apply, Finsupp.add_apply,
      Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply, Fin.isValue, ite_true,
      Fin.reduceEq, ite_false, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at r1 r2
    have h2 : (2 : F) ≠ 0 := two_ne_zero
    exact ⟨neg_eq_zero.1 r1.symm, (mul_eq_zero.1 r2.symm).resolve_left h2⟩
  have hz2_ker := hker (adV (𝔾).QV Z (𝐟 2)) (by rw [hcomm_at, gl2E0_adV_f2, map_zero])
  -- `adV Z (𝐟 2) = λ • 𝐟 2`, and `adV Z (2 • 𝐟 2) = adV gl2E0 (adV Z (𝐟 1))`, whose
  -- `𝐟 2`-coefficient is `2 * (adV Z (𝐟 1))_1`.
  set w2 := adV (𝔾).QV Z (𝐟 2)
  set w1 := adV (𝔾).QV Z (𝐟 1)
  set w0 := adV (𝔾).QV Z (𝐟 0)
  have hw2 : w2 = 𝐟.repr w2 2 • 𝐟 2 := by
    refine 𝐟.ext_elem fun j => ?_
    fin_cases j <;> simp [hz2_ker.1, hz2_ker.2]
  have hw1_step := hcomm_at (𝐟 1)
  rw [gl2E0_adV_f1, map_smul] at hw1_step
  have hw1_expand : adV (𝔾).QV gl2E0 w1 = -(𝐟.repr w1 0) • 𝐟 1 + (2 * 𝐟.repr w1 1) • 𝐟 2 := by
    have hv' : w1 = 𝐟.repr w1 0 • 𝐟 0 + 𝐟.repr w1 1 • 𝐟 1 + 𝐟.repr w1 2 • 𝐟 2 := by
      have := (𝐟.sum_repr w1).symm; rw [Fin.sum_univ_three] at this; simpa [add_assoc] using this
    conv_lhs => rw [hv']
    simp only [map_add, map_smul, gl2E0_adV_f0, gl2E0_adV_f1, gl2E0_adV_f2, smul_zero, add_zero,
      smul_neg, neg_smul, smul_smul, mul_comm]
  rw [hw1_expand] at hw1_step
  change _ = (2 : F) • w2 at hw1_step
  rw [hw2, smul_smul] at hw1_step
  have hr10 : 𝐟.repr w1 0 = 0 := by
    have := congrArg (fun v => 𝐟.repr v 1) hw1_step
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Basis.repr_self,
      Finsupp.single_apply, Fin.isValue, ite_true, Fin.reduceEq, ite_false, smul_eq_mul,
      mul_one, mul_zero, add_zero] at this
    exact neg_eq_zero.1 this
  have hr11 : 𝐟.repr w1 1 = 𝐟.repr w2 2 := by
    have := congrArg (fun v => 𝐟.repr v 2) hw1_step
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Basis.repr_self,
      Finsupp.single_apply, Fin.isValue, ite_true, Fin.reduceEq, ite_false, smul_eq_mul,
      mul_one, mul_zero, zero_add] at this
    exact mul_left_cancel₀ two_ne_zero this
  -- Skewness on `(𝐟 1, 𝐟 1)` kills `𝐟.repr w1 1`, hence kills `𝐟.repr w2 2`, hence `w2 = 0`.
  have hr11_zero : 𝐟.repr w1 1 = 0 := by
    have h := hpol (𝐟 1) (𝐟 1)
    rw [GGPData.gl2_polar, GGPData.gl2_polar] at h
    simp only [Basis.repr_self, Finsupp.single_apply, Fin.isValue, ite_true, Fin.reduceEq,
      ite_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h
    have h' : 2 * 𝐟.repr w1 1 = -(2 * 𝐟.repr w1 1) := h
    have := CharZero.eq_neg_self_iff.1 h'
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have hr22_zero : 𝐟.repr w2 2 = 0 := hr11.symm.trans hr11_zero
  have hw2_zero : w2 = 0 := by rw [hw2, hr22_zero, zero_smul]
  -- Now `adV Z` kills `𝐟 2` and sends `𝐟 1 ↦ c • 𝐟 2`, so `adV Z = (c/2) • adV gl2E0`.
  set c := 𝐟.repr w1 2
  have hw1 : w1 = c • 𝐟 2 := by
    refine 𝐟.ext_elem fun j => ?_
    fin_cases j <;> simp [hr10, hr11_zero, c]
  have hw0_step := hcomm_at (𝐟 0)
  rw [gl2E0_adV_f0, map_neg] at hw0_step
  change adV (𝔾).QV gl2E0 w0 = -w1 at hw0_step
  rw [hw1] at hw0_step
  have hw0_expand : adV (𝔾).QV gl2E0 w0 = -(𝐟.repr w0 0) • 𝐟 1 + (2 * 𝐟.repr w0 1) • 𝐟 2 := by
    have hv' : w0 = 𝐟.repr w0 0 • 𝐟 0 + 𝐟.repr w0 1 • 𝐟 1 + 𝐟.repr w0 2 • 𝐟 2 := by
      have := (𝐟.sum_repr w0).symm; rw [Fin.sum_univ_three] at this; simpa [add_assoc] using this
    conv_lhs => rw [hv']
    simp only [map_add, map_smul, gl2E0_adV_f0, gl2E0_adV_f1, gl2E0_adV_f2, smul_zero, add_zero,
      smul_neg, neg_smul, smul_smul, mul_comm]
  rw [hw0_expand] at hw0_step
  have hr00 : 𝐟.repr w0 0 = 0 := by
    have := congrArg (fun v => 𝐟.repr v 1) hw0_step
    simp only [map_add, map_neg, map_smul, Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply,
      Basis.repr_self, Finsupp.single_apply, Fin.isValue, ite_true, Fin.reduceEq, ite_false,
      smul_eq_mul, mul_one, mul_zero, add_zero, neg_zero] at this
    exact neg_eq_zero.1 this
  have hr01 : 2 * 𝐟.repr w0 1 = -c := by
    have := congrArg (fun v => 𝐟.repr v 2) hw0_step
    simp only [map_add, map_neg, map_smul, Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply,
      Basis.repr_self, Finsupp.single_apply, Fin.isValue, ite_true, Fin.reduceEq, ite_false,
      smul_eq_mul, mul_one, mul_zero, zero_add] at this
    exact this
  have hr02 : 𝐟.repr w0 2 = 0 := by
    have h := hpol (𝐟 0) (𝐟 0)
    rw [GGPData.gl2_polar, GGPData.gl2_polar] at h
    simp only [Basis.repr_self, Finsupp.single_apply, Fin.isValue, ite_true, Fin.reduceEq,
      ite_false, mul_zero, zero_mul, add_zero, zero_add, one_mul] at h
    exact CharZero.eq_neg_self_iff.1 h
  have hw0 : w0 = (-(c / 2)) • 𝐟 1 := by
    refine 𝐟.ext_elem fun j => ?_
    fin_cases j
    · simp [hr00]
    · simp only [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
        Fin.mk_one, ite_true, smul_eq_mul, mul_one]
      have h2 : (2 : F) ≠ 0 := two_ne_zero
      exact mul_left_cancel₀ h2 (by
        change 2 * 𝐟.repr w0 1 = 2 * -(c / 2)
        rw [hr01, mul_neg, mul_div_cancel₀ _ h2])
    · simp [hr02]
  have had_eq : adV (𝔾).QV (Z - (c / 2) • gl2E0) = 0 := by
    refine 𝐟.ext fun j => ?_
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      sub_eq_zero]
    fin_cases j
    · change w0 = (c / 2) • adV (𝔾).QV gl2E0 (𝐟 0)
      rw [hw0, gl2E0_adV_f0, smul_neg, neg_smul]
    · change w1 = (c / 2) • adV (𝔾).QV gl2E0 (𝐟 1)
      rw [hw1, gl2E0_adV_f1, smul_smul, div_mul_cancel₀ _ two_ne_zero]
    · change w2 = (c / 2) • adV (𝔾).QV gl2E0 (𝐟 2)
      rw [hw2_zero, gl2E0_adV_f2, smul_zero]
  obtain ⟨r, hr⟩ := eq_algebraMap_of_adV_eq_zero (𝔾).nondeg_QV
    (sub_mem hZg ((gspin (𝔾).QV).smul_mem _ gl2E0_mem_gspin)) had_eq
  exact ⟨r, c / 2, eq_add_of_sub_eq hr⟩

/-- **Main (V4) check**: on the non-abelian group `gl2Data` (`GL₁ × GSpin₃ ≅ GL₁ × GL₂`) with the
proper Levi `gl2Levi` (`M ≠ G`), at `y = 1`, there is a **nonzero** regular nilpotent orbit `O`
satisfying both conjuncts of `waldspurger_regular_isInducedFrom`, proved **axiom-free**. -/
theorem check_gl2Data_properLevi :
    (𝕃).M ≠ ⊤ ∧
    let y : (𝔾).ambientˣ := 1
    ∃ (_ : y ∈ (𝕃).toFlagLeviDatum.Mamb) (_ : IsSS F (y : (𝔾).ambient))
      (O : NilOrbit (grpCentralizer (𝔾).G y) (lieCentralizer (𝔾).lie (y : (𝔾).ambient))),
      O ≠ zeroOrbit _ _ ∧
      O ∈ NilReg _ _ ∧
      ((∃ O₁ ∈ NilReg (grpCentralizer (𝕃).toFlagLeviDatum.Mamb y)
          (lieCentralizer (𝕃).toFlagLeviDatum.lie (y : (𝔾).ambient)),
        IsInducedFrom (lieCentralizer ((𝔾).unipLie (𝕃).FW (𝕃).FV) (y : (𝔾).ambient) : Set (𝔾).ambient)
          (Subtype.val '' nilOrbitSet O) (Subtype.val '' nilOrbitSet O₁)) ∧
      (∀ Y ∈ lieCentralizer (𝕃).toFlagLeviDatum.lie (y : (𝔾).ambient),
        ∀ Y' ∈ lieCentralizer (𝕃).toFlagLeviDatum.lie (y : (𝔾).ambient),
        ∀ N ∈ lieCentralizer ((𝔾).unipLie (𝕃).FW (𝕃).FV) (y : (𝔾).ambient),
        ∀ N' ∈ lieCentralizer ((𝔾).unipLie (𝕃).FW (𝕃).FV) (y : (𝔾).ambient),
        Y + N ∈ Subtype.val '' nilOrbitSet O → Y' + N' ∈ Subtype.val '' nilOrbitSet O →
        ∃ m ∈ grpCentralizer (𝕃).toFlagLeviDatum.Mamb y,
          (m : (𝔾).ambient) * Y * ((m⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient) = Y')) := by
  refine ⟨GGPData.gl2_M_ne_top (F := F), ?_⟩
  intro y
  have h1M : y ∈ (𝕃).toFlagLeviDatum.Mamb := (𝕃).toFlagLeviDatum.Mamb.one_mem
  have h1ss : IsSS F (y : (𝔾).ambient) := by
    unfold IsSS; simp only [y, Units.val_one, LinearMap.mulLeft_one]; exact Module.End.isSemisimple_id
  let N0 : (𝔾).ambient := (0, gl2E0)
  have hN0_lie : N0 ∈ lieCentralizer (𝔾).lie (y : (𝔾).ambient) :=
    mem_lieCentralizer.2 ⟨⟨zero_mem _, gl2E0_mem_gspin⟩, by simp [y]⟩
  have hN0_nil : IsNilpotent N0 :=
    ⟨2, Prod.ext (by simp [N0]) (by simp [N0, pow_two, gl2E0_sq])⟩
  let O : NilOrbit (grpCentralizer (𝔾).G y) (lieCentralizer (𝔾).lie (y : (𝔾).ambient)) :=
    Quotient.mk (nilSetoid _ _) ⟨N0, hN0_lie, hN0_nil⟩
  have hO_ne : O ≠ zeroOrbit _ _ := by
    intro heq
    obtain ⟨g, -, hg⟩ := Quotient.exact heq
    have h0 : N0 = 0 := by
      have := congrArg (fun z => ((g⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient) * z * (g : (𝔾).ambient)) hg
      simpa [mul_assoc] using this
    exact gl2E0_ne_zero (congrArg Prod.snd h0)
  -- Check `O ∈ NilReg`: `finrank (lieCentralizer 𝔤_1 N0) = 3 ≤ finrank (lieCentralizer 𝔤_1 Z)` for all `Z ∈ 𝔤_1`.
  have hO_reg : O ∈ NilReg _ _ := by
    refine (mk_mem_nilReg_iff (fun g hg X hX => conj_mem_lieCentralizer (𝔾).conj_mem_lie_of_mem hg hX)
      ⟨N0, hN0_lie, hN0_nil⟩).2 ⟨hN0_lie, hN0_nil, ?_⟩
    -- Any `Z ∈ 𝔤_1` commutes with `(1, 0)`, `(0, 1)`, and `Z` itself; if `adV Z.2 = 0` then `Z` commutes with ALL of `𝔤_1`,
    -- which contains `(1,0), (0,1), (0, gl2E0)`. In both cases `finrank (lieCentralizer 𝔤_1 Z) ≥ 3`.
    have hge3 : ∀ Z ∈ lieCentralizer (𝔾).lie (y : (𝔾).ambient),
        3 ≤ finrank F ↥(lieCentralizer (lieCentralizer (𝔾).lie (y : (𝔾).ambient)) Z) := by
      intro Z hZ
      have hZlie : Z ∈ (𝔾).lie := (mem_lieCentralizer.1 hZ).1
      have h10 : ((1 : CliffordAlgebra (𝔾).QW), (0 : CliffordAlgebra (𝔾).QV)) ∈
          lieCentralizer (lieCentralizer (𝔾).lie (y : (𝔾).ambient)) Z :=
        mem_lieCentralizer.2 ⟨mem_lieCentralizer.2 ⟨⟨one_mem_gspin _, zero_mem _⟩, by simp [y]⟩,
          Prod.ext (by simp) (by simp)⟩
      have h01 : ((0 : CliffordAlgebra (𝔾).QW), (1 : CliffordAlgebra (𝔾).QV)) ∈
          lieCentralizer (lieCentralizer (𝔾).lie (y : (𝔾).ambient)) Z :=
        mem_lieCentralizer.2 ⟨mem_lieCentralizer.2 ⟨⟨zero_mem _, one_mem_gspin _⟩, by simp [y]⟩,
          Prod.ext (by simp) (by simp)⟩
      have hli : ∀ v : (𝔾).ambient, v ∈ lieCentralizer (lieCentralizer (𝔾).lie (y : (𝔾).ambient)) Z →
          adV (𝔾).QV v.2 ≠ 0 →
          LinearIndependent F ![((1, 0) : (𝔾).ambient), (0, 1), v] := by
        intro v _ hv
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h1 := congrArg Prod.fst hc
        have h2 := congrArg Prod.snd hc
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_zero, add_zero, zero_add, Prod.fst_zero, Prod.snd_zero] at h1 h2
        have h2' : c 1 • (1 : CliffordAlgebra (𝔾).QV) + c 2 • v.2 = 0 := h2
        have hc2 : c 2 = 0 := by
          have := congrArg (adV (𝔾).QV) h2'
          rw [map_add, map_smul, map_smul, show (1 : CliffordAlgebra (𝔾).QV) = algebraMap F _ 1 from rfl,
            adV_algebraMap, smul_zero, zero_add, map_zero] at this
          exact (smul_eq_zero.1 this).resolve_right hv
        rw [hc2, zero_smul, add_zero] at h2'
        have hc1 : c 1 = 0 := (smul_eq_zero.1 h2').resolve_right one_ne_zero
        have h1' : c 0 • (1 : CliffordAlgebra (𝔾).QW) + c 2 • v.1 = 0 := h1
        rw [hc2, zero_smul, add_zero] at h1'
        have hc0 : c 0 = 0 := (smul_eq_zero.1 h1').resolve_right one_ne_zero
        intro i; fin_cases i <;> assumption
      by_cases had : adV (𝔾).QV Z.2 = 0
      · obtain ⟨r, hr⟩ := eq_algebraMap_of_adV_eq_zero (𝔾).nondeg_QV hZlie.2 had
        have hN0c : N0 ∈ lieCentralizer (lieCentralizer (𝔾).lie (y : (𝔾).ambient)) Z :=
          mem_lieCentralizer.2 ⟨hN0_lie, Prod.ext (by simp [N0]) (by simp only [Prod.snd_mul, hr]; exact Algebra.commutes r _)⟩
        have hN0ad : adV (𝔾).QV N0.2 ≠ 0 := by
          intro h
          have h0 := congrArg (fun f => f (𝐟 0)) h
          simp only [N0, gl2E0_adV_f0, LinearMap.zero_apply] at h0
          exact 𝐟.ne_zero 1 (neg_eq_zero.1 h0)
        have hli3 := hli N0 hN0c hN0ad
        have hli_sub : LinearIndependent F
            (fun i : Fin 3 => (⟨![((1, 0) : (𝔾).ambient), (0, 1), N0] i,
              by fin_cases i <;> assumption⟩ :
                ↥(lieCentralizer (lieCentralizer (𝔾).lie (y : (𝔾).ambient)) Z))) :=
          hli3.of_comp (lieCentralizer (lieCentralizer (𝔾).lie (y : (𝔾).ambient)) Z).toSubmodule.subtype
        simpa using hli_sub.fintype_card_le_finrank
      · have hZc : Z ∈ lieCentralizer (lieCentralizer (𝔾).lie (y : (𝔾).ambient)) Z :=
          mem_lieCentralizer.2 ⟨hZ, rfl⟩
        have hli3 := hli Z hZc had
        have hli_sub : LinearIndependent F
            (fun i : Fin 3 => (⟨![((1, 0) : (𝔾).ambient), (0, 1), Z] i,
              by fin_cases i <;> assumption⟩ :
                ↥(lieCentralizer (lieCentralizer (𝔾).lie (y : (𝔾).ambient)) Z))) :=
          hli3.of_comp (lieCentralizer (lieCentralizer (𝔾).lie (y : (𝔾).ambient)) Z).toSubmodule.subtype
        simpa using hli_sub.fintype_card_le_finrank
    -- Upper bound: `finrank (lieCentralizer 𝔤_1 N0) ≤ 3` via `gl2_cent_gl2E0_eq_span`.
    have hle3 : finrank F ↥(lieCentralizer (lieCentralizer (𝔾).lie (y : (𝔾).ambient)) N0) ≤ 3 := by
      let φ : (Fin 3 → F) →ₗ[F] (𝔾).ambient :=
        { toFun := fun c => (algebraMap F _ (c 0), algebraMap F _ (c 1) + c 2 • gl2E0)
          map_add' := fun a b => Prod.ext (by simp) (by simp [add_smul]; abel)
          map_smul' := fun s a => Prod.ext (by simp [Algebra.algebraMap_eq_smul_one, smul_smul])
            (by simp [Algebra.algebraMap_eq_smul_one, smul_add, smul_smul]) }
      have hsub : (lieCentralizer (lieCentralizer (𝔾).lie (y : (𝔾).ambient)) N0).toSubmodule ≤
          LinearMap.range φ := by
        intro Z hZ
        have hZ1 := (mem_lieCentralizer.1 (mem_lieCentralizer.1 hZ).1).1
        have hZcomm := (mem_lieCentralizer.1 hZ).2
        obtain ⟨r0, hr0⟩ := eq_algebraMap_of_adV_eq_zero (𝔾).nondeg hZ1.1
          (LinearMap.ext fun v => Subsingleton.elim _ _)
        obtain ⟨r1, a, hZ2⟩ := gl2_cent_gl2E0_eq_span
          (mem_lieCentralizer.2 ⟨hZ1.2, congrArg Prod.snd hZcomm⟩)
        exact ⟨![r0, r1, a], Prod.ext hr0.symm hZ2.symm⟩
      calc finrank F ↥(lieCentralizer (lieCentralizer (𝔾).lie (y : (𝔾).ambient)) N0)
          ≤ finrank F (LinearMap.range φ) := Submodule.finrank_mono hsub
        _ ≤ finrank F (Fin 3 → F) := LinearMap.finrank_range_le φ
        _ = 3 := Module.finrank_fin_fun F
    have heq3 : finrank F ↥(lieCentralizer (lieCentralizer (𝔾).lie (y : (𝔾).ambient)) N0) = 3 :=
      le_antisymm hle3 (hge3 N0 hN0_lie)
    let f : ↥(lieCentralizer (𝔾).lie (y : (𝔾).ambient)) → ℕ :=
      fun Z => finrank F ↥(lieCentralizer (lieCentralizer (𝔾).lie (y : (𝔾).ambient)) (Z : (𝔾).ambient))
    have hrank3 : (⨅ Z, f Z) = 3 :=
      le_antisymm ((nat_iInf_le f ⟨N0, hN0_lie⟩).trans_eq heq3)
        (le_ciInf fun Z => hge3 Z.1 Z.2)
    exact heq3.trans hrank3.symm
  -- Conjunct 1: `O₁ = zeroOrbit ∈ NilReg M_1 𝔪_1` and `IsInducedFrom 𝔲_1 O O₁` with `U = {0}ᶜ`.
  let O₁ := zeroOrbit (F := F) (grpCentralizer (𝕃).toFlagLeviDatum.Mamb y)
    (lieCentralizer (𝕃).toFlagLeviDatum.lie (y : (𝔾).ambient))
  have hO₁_reg : O₁ ∈ NilReg _ _ := by
    refine (mk_mem_nilReg_iff
      (fun g hg X hX => conj_mem_lieCentralizer (fun k hk _ hY => (𝕃).toFlagLeviDatum.conj_mem_lie hk hY) hg hX)
      ⟨0, zero_mem _, IsNilpotent.zero⟩).2 ⟨zero_mem _, IsNilpotent.zero, ?_⟩
    have hcomm : ∀ X ∈ lieCentralizer (𝕃).toFlagLeviDatum.lie (y : (𝔾).ambient),
        lieCentralizer (lieCentralizer (𝕃).toFlagLeviDatum.lie (y : (𝔾).ambient)) X =
          lieCentralizer (𝕃).toFlagLeviDatum.lie (y : (𝔾).ambient) := fun X hX =>
      le_antisymm inf_le_left fun Z hZ => mem_lieCentralizer.2
        ⟨hZ, gl2_levi_lie_comm (mem_lieCentralizer.1 hX).1 (mem_lieCentralizer.1 hZ).1⟩
    have : Nonempty ↥(lieCentralizer (𝕃).toFlagLeviDatum.lie (y : (𝔾).ambient)) := ⟨⟨0, zero_mem _⟩⟩
    unfold lieRank
    have hall : ∀ X : ↥(lieCentralizer (𝕃).toFlagLeviDatum.lie (y : (𝔾).ambient)),
        finrank F ↥(lieCentralizer (lieCentralizer (𝕃).toFlagLeviDatum.lie (y : (𝔾).ambient))
          (X : (𝔾).ambient)) =
          finrank F ↥(lieCentralizer (𝕃).toFlagLeviDatum.lie (y : (𝔾).ambient)) :=
      fun X => by rw [hcomm _ X.2]
    simp_rw [hall]
    rw [ciInf_const, hcomm 0 (zero_mem _)]
  have hO₁_set : Subtype.val '' nilOrbitSet O₁ = {0} := by
    ext Z
    constructor
    · rintro ⟨W, ⟨hWn, -⟩, rfl⟩
      have h0 : W.1 + 0 = W.1 := add_zero _
      exact gl2_levi_part_eq_zero_of_isNilpotent_add (mem_lieCentralizer.1 W.2).1 (zero_mem _)
        (h0.symm ▸ hWn)
    · rintro rfl
      exact ⟨0, ⟨IsNilpotent.zero, rfl⟩, rfl⟩
  have hInd : IsInducedFrom (lieCentralizer ((𝔾).unipLie (𝕃).FW (𝕃).FV) (y : (𝔾).ambient) : Set (𝔾).ambient)
      (Subtype.val '' nilOrbitSet O) (Subtype.val '' nilOrbitSet O₁) := by
    refine ⟨({(0 : (𝔾).ambient)})ᶜ, isClosed_singleton.isOpen_compl, ?_, ?_⟩
    · refine ⟨N0, fun h0 => gl2E0_ne_zero (congrArg Prod.snd h0), 0, ?_, N0, ?_, zero_add N0⟩
      · rw [hO₁_set]; exact Set.mem_singleton 0
      · exact mem_lieCentralizer.2 ⟨⟨zero_mem _, gl2E0_mem_flagUnipLie⟩, by simp [y]⟩
    · rintro Z ⟨hZ0, Y, hY, N, hN, rfl⟩
      rw [hO₁_set, Set.mem_singleton_iff] at hY
      subst hY
      dsimp only at hZ0 ⊢
      rw [zero_add] at hZ0 ⊢
      have hNu : N ∈ (𝔾).unipLie (𝕃).FW (𝕃).FV := (mem_lieCentralizer.1 hN).1
      have hN1 : N.1 = 0 := by
        have h0 : flagUnipLie (𝔾).QW (𝕃).FW = ⊥ := flagUnipLie_of_len_eq_zero (𝔾).nondeg rfl
        have hmem : N.1 ∈ (⊥ : LieSubalgebra F _) := h0 ▸ hNu.1
        rwa [LieSubalgebra.mem_bot] at hmem
      obtain ⟨a, ha⟩ := mem_gl2_flagUnipLie_iff.1 hNu.2
      have ha0 : a ≠ 0 := by
        rintro rfl
        apply hZ0
        exact Prod.ext hN1 (by simpa using ha)
      let c : Fˣ := (Units.mk0 a ha0)⁻¹
      let g : (𝔾).ambientˣ := ((𝔾).inr (GGPData.gl2Torus c) : (𝔾).G)
      have hg : g ∈ grpCentralizer (𝔾).G y :=
        ⟨((𝔾).inr (GGPData.gl2Torus c)).2, Subgroup.mem_centralizer_singleton_iff.2 (by simp [y])⟩
      refine ⟨⟨N, mem_lieCentralizer.2 ⟨(𝔾).parabolicLie_le_lie ((𝔾).unipLie_le_parabolicLie hNu), by simp [y]⟩⟩,
        ⟨(𝔾).isNilpotent_of_mem_unipLie hNu, Quotient.sound ⟨g⁻¹, (grpCentralizer _ _).inv_mem hg, ?_⟩⟩, rfl⟩
      -- Show `g⁻¹ * N * g = N0`, i.e., `g * N0 * g⁻¹ = N`
      have hconj : (g : (𝔾).ambient) * N0 * ((g⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient) = N := by
        refine Prod.ext ?_ ?_
        · simp [g, N0, hN1, GGPData.gl2_inr_val]
        · have h1 := gl2Torus_conj_gl2E0 (F := F) c
          have hc : ((c : F)⁻¹) = a := by simp [c]
          rw [hc] at h1
          exact h1.trans ha.symm
      calc ((g⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient) * N * (((g⁻¹)⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient)
          = ((g⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient) * ((g : (𝔾).ambient) * N0 * ((g⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient)) *
              (g : (𝔾).ambient) := by rw [hconj, inv_inv]
        _ = N0 := by simp [mul_assoc]
  refine ⟨h1M, h1ss, O, hO_ne, hO_reg, ⟨O₁, hO₁_reg, hInd⟩, ?_⟩
  -- Conjunct 2: uniqueness: `Y + N ∈ O` forces `Y + N` nilpotent, hence `Y = 0`.
  rintro Y hY Y' hY' N hN N' hN' hYN hY'N'
  obtain ⟨W, ⟨hWn, -⟩, hWY⟩ := hYN
  obtain ⟨W', ⟨hW'n, -⟩, hW'Y'⟩ := hY'N'
  have hY0 : Y = 0 := gl2_levi_part_eq_zero_of_isNilpotent_add (mem_lieCentralizer.1 hY).1
    (mem_lieCentralizer.1 hN).1 (hWY ▸ hWn)
  have hY'0 : Y' = 0 := gl2_levi_part_eq_zero_of_isNilpotent_add (mem_lieCentralizer.1 hY').1
    (mem_lieCentralizer.1 hN').1 (hW'Y' ▸ hW'n)
  exact ⟨1, Subgroup.one_mem _, by rw [hY0, hY'0]; simp⟩

/-- **Additional (V4b) check (non-central semisimple `y` in proper Levi)**: on `gl2Data` + `gl2Levi`
at the non-central semisimple element `y = inr (gl2Torus c)` (`c ≠ 1`), `G_y = M_y = T` and `𝔲_y = 0`,
and both conjuncts hold axiom-free. -/
theorem check_gl2Data_noncentral_ss {c : Fˣ} (hc : (c : F) ≠ 1) :
    let y : (𝔾).ambientˣ := ((𝔾).inr (GGPData.gl2Torus c) : (𝔾).G)
    y ∈ (𝕃).toFlagLeviDatum.Mamb ∧ IsSS F (y : (𝔾).ambient) ∧
    ∃ O : NilOrbit (grpCentralizer (𝔾).G y) (lieCentralizer (𝔾).lie (y : (𝔾).ambient)),
      O ∈ NilReg _ _ ∧
      ((∃ O₁ ∈ NilReg (grpCentralizer (𝕃).toFlagLeviDatum.Mamb y)
          (lieCentralizer (𝕃).toFlagLeviDatum.lie (y : (𝔾).ambient)),
        IsInducedFrom (lieCentralizer ((𝔾).unipLie (𝕃).FW (𝕃).FV) (y : (𝔾).ambient) : Set (𝔾).ambient)
          (Subtype.val '' nilOrbitSet O) (Subtype.val '' nilOrbitSet O₁)) ∧
      (∀ Y ∈ lieCentralizer (𝕃).toFlagLeviDatum.lie (y : (𝔾).ambient),
        ∀ Y' ∈ lieCentralizer (𝕃).toFlagLeviDatum.lie (y : (𝔾).ambient),
        ∀ N ∈ lieCentralizer ((𝔾).unipLie (𝕃).FW (𝕃).FV) (y : (𝔾).ambient),
        ∀ N' ∈ lieCentralizer ((𝔾).unipLie (𝕃).FW (𝕃).FV) (y : (𝔾).ambient),
        Y + N ∈ Subtype.val '' nilOrbitSet O → Y' + N' ∈ Subtype.val '' nilOrbitSet O →
        ∃ m ∈ grpCentralizer (𝕃).toFlagLeviDatum.Mamb y,
          (m : (𝔾).ambient) * Y * ((m⁻¹ : (𝔾).ambientˣ) : (𝔾).ambient) = Y')) := by
  intro y
  have hyM : y ∈ (𝕃).toFlagLeviDatum.Mamb := ⟨_, GGPData.gl2_torus_mem_M c, rfl⟩
  have hyss : IsSS F (y : (𝔾).ambient) := GGPData.gl2_isSS_torus hc
  have hreg := GGPData.gl2_torus_mem_regularSet hc
  have hUnip0 : (lieCentralizer ((𝔾).unipLie (𝕃).FW (𝕃).FV) (y : (𝔾).ambient) : Set (𝔾).ambient) = {0} := by
    ext N
    simp only [SetLike.mem_coe, mem_lieCentralizer, Set.mem_singleton_iff]
    refine ⟨fun ⟨hNu, hNc⟩ => ?_, fun h => h ▸ ⟨zero_mem _, by simp⟩⟩
    have hN1 : N.1 = 0 := by
      have h0 : flagUnipLie (𝔾).QW (𝕃).FW = ⊥ := flagUnipLie_of_len_eq_zero (𝔾).nondeg rfl
      have hmem : N.1 ∈ (⊥ : LieSubalgebra F _) := h0 ▸ hNu.1
      rwa [LieSubalgebra.mem_bot] at hmem
    obtain ⟨a, ha⟩ := mem_gl2_flagUnipLie_iff.1 hNu.2
    have hcomm2 : ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) *
        N.2 * (((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ)⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) :
          CliffordAlgebra (𝔾).QV) = N.2 := by
      have h2 := congrArg Prod.snd hNc
      change ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) * N.2 =
        N.2 * ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) at h2
      have hmul1 : ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) *
          (((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ)⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) :
            CliffordAlgebra (𝔾).QV) = 1 :=
        Units.mul_inv (GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ)
      calc ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) * N.2 *
            (((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ)⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) :
              CliffordAlgebra (𝔾).QV)
          = N.2 * (((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) *
              (((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ)⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) :
                CliffordAlgebra (𝔾).QV)) := by rw [h2, mul_assoc]
        _ = N.2 * 1 := congrArg (N.2 * ·) hmul1
        _ = N.2 := mul_one N.2
    rw [ha, mul_smul_comm, smul_mul_assoc, gl2Torus_conj_gl2E0, smul_smul] at hcomm2
    have hci : (c : F)⁻¹ ≠ 1 := by rwa [ne_eq, inv_eq_one]
    have ha0 : a = 0 := by
      by_contra ha0
      have : (a * (c : F)⁻¹ - a) • gl2E0 (F := F) = 0 := by
        rw [sub_smul, hcomm2, sub_self]
      have hcoef := (smul_eq_zero.1 this).resolve_right gl2E0_ne_zero
      exact hci (mul_left_cancel₀ ha0 (by linear_combination hcoef))
    exact Prod.ext hN1 (by rw [ha, ha0, zero_smul]; rfl)
  -- Both `𝔤_y` and `𝔪_y` are abelian, and every nilpotent element of `𝔤_y` is `0`.
  have hlie_le_L : lieCentralizer (𝔾).lie (y : (𝔾).ambient) ≤ (𝕃).toFlagLeviDatum.lie := by
    intro Z hZ
    have hZ1 := (mem_lieCentralizer.1 hZ).1
    have hZc := (mem_lieCentralizer.1 hZ).2
    refine ⟨⟨hZ1.1, fun _ => LinearMap.ext fun v => Subsingleton.elim _ _⟩, ⟨hZ1.2, fun w => ?_⟩⟩
    have hso : adV (𝔾).QV Z.2 ∈ soCent (𝔾).QV (specP (𝔾).QV (GGPData.gl2Torus c) : Module.End F (𝔾).V) :=
      mem_soCent.2 ⟨bform_adV hZ1.2, ((commute_iff_adV (𝔾).nondeg_QV _ hZ1.2).mp (congrArg Prod.snd hZc)).symm⟩
    change adV (𝔾).QV Z.2 ∘ₗ wtProj (𝔾).stdBasis (𝔾).stdWt w =
      wtProj (𝔾).stdBasis (𝔾).stdWt w ∘ₗ adV (𝔾).QV Z.2
    refine (𝔾).stdBasis.ext fun j => ?_
    rcases j with j | j
    · exact j.elim0
    · set lam := 𝐟.repr (adV (𝔾).QV Z.2 (𝐟 j)) j
      have hd : adV (𝔾).QV Z.2 (𝐟 j) = lam • 𝐟 j := GGPData.gl2_soCent_diag hc hso j
      have hscale : ∃ u : F, u ≠ 0 ∧ 𝐟 j = u • (𝔾).stdBasis (Sum.inr j) := by
        rw [GGPData.gl2Basis_eq]
        fin_cases j
        · exact ⟨1, one_ne_zero, rfl⟩
        · exact ⟨1, one_ne_zero, rfl⟩
        · exact ⟨(2 : F)⁻¹, inv_ne_zero two_ne_zero, rfl⟩
      obtain ⟨u, hu, hfu⟩ := hscale
      have hdj : adV (𝔾).QV Z.2 ((𝔾).stdBasis (Sum.inr j)) =
          lam • (𝔾).stdBasis (Sum.inr j) := by
        rw [hfu, map_smul, smul_comm] at hd
        exact smul_right_injective _ hu hd
      simp only [LinearMap.comp_apply, wtProj_basis, hdj, map_smul]
      split_ifs
      · exact hdj
      · simp
  have hnil0 : ∀ Z ∈ lieCentralizer (𝔾).lie (y : (𝔾).ambient), IsNilpotent Z → Z = 0 :=
    fun Z hZ hZn => gl2_levi_part_eq_zero_of_isNilpotent_add (hlie_le_L hZ) (zero_mem _) (by simpa using hZn)
  have hcomm_sub : ∀ (𝔥 : LieSubalgebra F (𝔾).ambient), 𝔥 ≤ lieCentralizer (𝔾).lie (y : (𝔾).ambient) →
      ∀ X ∈ 𝔥, lieCentralizer 𝔥 X = 𝔥 := fun 𝔥 hle X hX =>
    le_antisymm inf_le_left fun Z hZ => mem_lieCentralizer.2
      ⟨hZ, gl2_levi_lie_comm (hlie_le_L (hle hX)) (hlie_le_L (hle hZ))⟩
  have hnilReg_zero : ∀ (H : Subgroup (𝔾).ambientˣ) (𝔥 : LieSubalgebra F (𝔾).ambient),
      (∀ g ∈ H, ∀ Y ∈ 𝔥, (g : (𝔾).ambient) * Y * (↑g⁻¹ : (𝔾).ambient) ∈ 𝔥) →
      𝔥 ≤ lieCentralizer (𝔾).lie (y : (𝔾).ambient) →
      zeroOrbit (F := F) H 𝔥 ∈ NilReg H 𝔥 := by
    intro H 𝔥 hH hle
    refine (mk_mem_nilReg_iff hH ⟨0, zero_mem _, IsNilpotent.zero⟩).2 ⟨zero_mem _, IsNilpotent.zero, ?_⟩
    have : Nonempty ↥𝔥 := ⟨⟨0, zero_mem _⟩⟩
    unfold lieRank
    have hall : ∀ X : ↥𝔥, finrank F ↥(lieCentralizer 𝔥 (X : (𝔾).ambient)) = finrank F ↥𝔥 :=
      fun X => by rw [hcomm_sub 𝔥 hle _ X.2]
    simp_rw [hall]
    rw [ciInf_const, hcomm_sub 𝔥 hle 0 (zero_mem _)]
  let O := zeroOrbit (F := F) (grpCentralizer (𝔾).G y) (lieCentralizer (𝔾).lie (y : (𝔾).ambient))
  let O₁ := zeroOrbit (F := F) (grpCentralizer (𝕃).toFlagLeviDatum.Mamb y)
    (lieCentralizer (𝕃).toFlagLeviDatum.lie (y : (𝔾).ambient))
  have hOset : Subtype.val '' nilOrbitSet O = {0} := by
    ext Z; constructor
    · rintro ⟨W, ⟨hWn, -⟩, rfl⟩; exact hnil0 W.1 W.2 hWn
    · rintro rfl; exact ⟨0, ⟨IsNilpotent.zero, rfl⟩, rfl⟩
  have hO₁set : Subtype.val '' nilOrbitSet O₁ = {0} := by
    ext Z; constructor
    · rintro ⟨W, ⟨hWn, -⟩, rfl⟩
      exact hnil0 W.1 (mem_lieCentralizer.2 ⟨(𝕃).toFlagLeviDatum.lie_le (mem_lieCentralizer.1 W.2).1,
        (mem_lieCentralizer.1 W.2).2⟩) hWn
    · rintro rfl; exact ⟨0, ⟨IsNilpotent.zero, rfl⟩, rfl⟩
  have hO : O ∈ NilReg _ _ := hnilReg_zero _ _
    (fun g hg X hX => conj_mem_lieCentralizer (𝔾).conj_mem_lie_of_mem hg hX) le_rfl
  have hO₁ : O₁ ∈ NilReg _ _ := hnilReg_zero _ _
    (fun g hg X hX => conj_mem_lieCentralizer (fun k hk _ hY => (𝕃).toFlagLeviDatum.conj_mem_lie hk hY) hg hX)
    (fun Z hZ => mem_lieCentralizer.2 ⟨(𝕃).toFlagLeviDatum.lie_le (mem_lieCentralizer.1 hZ).1,
      (mem_lieCentralizer.1 hZ).2⟩)
  refine ⟨hyM, hyss, O, hO, ⟨O₁, hO₁, ?_⟩, ?_⟩
  · rw [hUnip0, hOset, hO₁set]
    exact isInducedFrom_zero_self (Set.singleton_nonempty 0)
  · rintro Y _ Y' _ N hN N' hN' hYN hY'N'
    have hN0 : N = 0 := by
      have : N ∈ (lieCentralizer ((𝔾).unipLie (𝕃).FW (𝕃).FV) (y : (𝔾).ambient) : Set (𝔾).ambient) := hN
      rwa [hUnip0, Set.mem_singleton_iff] at this
    have hN'0 : N' = 0 := by
      have : N' ∈ (lieCentralizer ((𝔾).unipLie (𝕃).FW (𝕃).FV) (y : (𝔾).ambient) : Set (𝔾).ambient) := hN'
      rwa [hUnip0, Set.mem_singleton_iff] at this
    rw [hN0, add_zero, hOset, Set.mem_singleton_iff] at hYN
    rw [hN'0, add_zero, hOset, Set.mem_singleton_iff] at hY'N'
    rw [hYN, hY'N']
    exact ⟨1, Subgroup.one_mem _, by simp⟩

end GL2ProperLevi

/-! ## Vacuity: no regular nilpotent orbit when `W` is not quasi-split -/

theorem check_non_quasiSplit_nilReg_empty {F : Type} [NontriviallyNormedField F] [PAdicField F]
    (d : GGPData F) (hnot : ¬ IsQuasiSplitQF d.QW) :
    NilReg (grpCentralizer d.G (1 : d.ambientˣ)) (lieCentralizer d.lie ((1 : d.ambientˣ) : d.ambient)) = ∅ := by
  ext O
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hO
  have h1 : IsSS F (((1 : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
    unfold IsSS; simp only [OneMemClass.coe_one, Units.val_one, LinearMap.mulLeft_one]
    exact Module.End.isSemisimple_id
  have hne : (NilReg (grpCentralizer d.G ((d.diag 1 : d.G) : d.ambientˣ))
      (lieCentralizer d.lie (((d.diag 1 : d.G) : d.ambientˣ) : d.ambient))).Nonempty := ⟨O, hO⟩
  have hqs := (nilReg_centralizer_nonempty_imp d 1 h1 hne).1
  have hfix : fixedSub (1 : GSpin d.QW) = ⊤ := by
    ext v; simp [fixedSub]
  have heq : Nonempty (d.QW.IsometryEquiv (d.QWfix (1 : GSpin d.QW))) :=
    ⟨{ toLinearEquiv := LinearEquiv.ofTop (fixedSub (1 : GSpin d.QW)) hfix |>.symm
       map_app' := fun v => rfl }⟩
  exact hnot (QuadClassify.isQuasiSplitQF_of_isometryEquiv heq.some.symm hqs)


/-! ## Automation probe -/

set_option maxHeartbeats 400000 in
/-- **Automation probe on the instantiated axiom.** `waldspurger_regular_isInducedFrom` applied at
`gl2Data`, `gl2Levi`, `y = 1` and the nonzero regular orbit of `check_gl2Data_properLevi`, with
both conjuncts destructured and the second one specialized at `Y = Y' = N = N' = 0`: `grind` and
`simp_all` do not prove `False`.  (Axioms left unapplied in context would make such a probe
pass whatever they say; these tactics do not instantiate universally quantified hypotheses.) -/
theorem automation_probe {F : Type} [NontriviallyNormedField F] [PAdicField F] : True := by
  obtain ⟨hMne, h1M, h1ss, O, hne, hO, -⟩ := check_gl2Data_properLevi (F := F)
  obtain ⟨⟨O₁, hO₁, U, hU, ⟨X, hXU, hX⟩, hsub⟩, hconj⟩ :=
    waldspurger_regular_isInducedFrom _ _ 1 h1M h1ss O hO
  have h0 := hconj 0 (zero_mem _) 0 (zero_mem _) 0 (zero_mem _) 0 (zero_mem _)
  fail_if_success (exfalso; grind)
  fail_if_success (exfalso; simp_all; done)
  trivial

end GSpinGGP.AxiomRedTeam.InducedOrbitCheck
