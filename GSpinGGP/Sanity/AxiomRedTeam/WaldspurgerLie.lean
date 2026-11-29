/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.WaldspurgerLie
import GSpinGGP.Sanity.AxiomRedTeam.Luo

/-!
# Checks of `waldspurger2010_thm_7_9`

* **Junk values.**  The truncated integrals vanish identically for `f = 0` or `θ = 0`
  (`IN_zero_right`, `IN_zero_left`), without the axiom; so for `f = 0` (very cuspidal) and any `τ`
  representing its orbital pairing, the axiom says `I(θ, τ) = 0` (`Igeom_eq_zero_of_f_zero`), and
  for `θ = 0` that `I(0, τ) = 0` (`Igeom_zero_left`).  The geometric side is built from the
  germs `germLie` (a choice among expansions when one exists), so these are statements about those
  choices: for `τ = 0` and `θ = 0` they hold whenever the chosen expansions of `0` vanish, which is
  the case when the regular coefficients are unique (Harish-Chandra 1999 Cor 5.10).  No
  contradiction is derivable from them alone.
* `0` is very cuspidal, and `τ = 0` represents its orbital pairing, so `Igeom_eq_zero_of_f_zero`
  is not vacuous in `θ`, `f`, `τ` (`isVeryCuspidal_zero`, `isThetaFW1_zero`).

* **Verified at `L0`** (`W = 0`, `V` a line, `r = 0`; the Luo datum of `Sanity/AxiomRedTeam/Luo.lean`):
  for every `W1Input`, every `θ`, `f` and every `τ` with `IsThetaFW1`, the conclusion holds without
  the axiom (`w1_conclusion_L0`): `I_N(θ, f) = κ_N(1) μ_G(G) θ(0) f(0)` (`w1_IN`), `κ_N(1) = 1` for
  `N` large (`w1_kappa_eventually`, from the special lattice `R₀`), and
  `I(θ, τ) = θ(0) τ(0) = μ_G(G) θ(0) f(0)` (`w1_Igeom`, `w1_tau`).  This checks the normalizations
  of `I_N` (Weil quotient, `du dh`, `exp`-compatible measures) against those of `I(θ, f)` (`𝒯`,
  `|W(H, T)|`, `ν(T)`, `D^H`, `Δ^r`, germs) and `θ_f`.  Hypotheses satisfiable there: every test
  function is very cuspidal (`w1_isVeryCuspidal`) and `τ ≡ μ_G(G) f(0)` satisfies `IsThetaFW1`
  (`w1_isThetaFW1`).

Not covered: a constructed `W1Input` (only quantified over); any datum with a nontrivial torus,
a nonzero nilpotent orbit, a nontrivial `U` or a proper parabolic.

# Checks of `waldspurger2010_lemme_6_1_exists_thetaF`

* **Verified at `L0`**: the hypotheses hold (`L0_nondeg_QV`, `L0_not_isHypPlane_QV`, every test
  function very cuspidal) and the conclusion holds without the axiom for every `μG` and `f`
  (`exists_thetaF_conclusion_L0`, witness `τ ≡ μ_G(G) f(0)`).
* **Pinned at `L0`**: the `τ` given by the axiom has `τ(0) = μ_G(G) f(0)`
  (`exists_thetaF_pinned_L0`).
* **Consistency with `waldspurger2010_thm_7_9`**: at `L0`, Thm 7.9 applied to the axiom's `τ`
  gives the limit computed without either axiom (`exists_thetaF_with_thm_7_9_L0`); on any Luo
  datum, for `f = 0`, the axiom's `τ` gives `I(θ, τ) = 0` (`exists_thetaF_zero`; `τ = 0` is also a
  witness, `isThetaFW1_zero`).
* **Junk values** (informal, not a Lean theorem).  `selfDualHaar` and `jHat` are chosen (`0` if none exists).  With
  `selfDualHaar = 0` the pairing clause reads `0 = 0` and `τ = 0` is a witness; with `jHat = 0`
  the quasi-character clause forces `τ` to vanish near each semisimple point on the regular set,
  which, with the pairing clause, says such a `τ` exists only if the orbital pairing of `f`
  vanishes.  So for `f` with nonzero pairing the axiom implies that some `ĵ(O, ·)` is nonzero,
  i.e. that orbit measures and the `ĵ(O, ·)` exist (hidden existence, as for
  `luo_lie_geomExpansion_SO` and `waldspurger2010_cor_5_9`; recorded in the axiom's docstring).
  For `V` a hyperbolic plane (excluded by `hV2`) the pairing integral over `G(F) ≅ F^×` diverges,
  the Bochner integral is `0`, and `τ = 0` would be a junk witness.
* **The witness is not unique, but Thm 7.9 does not see the choice** (informal).  Two witnesses
  `τ`, `τ'` for the same `f` agree on the regular set: `τ - τ'` pairs to `0` against every test
  function, the self-dual measure is a Haar measure, and both are continuous on the open regular
  set.  `Igeom` reads `τ` only at regular points, through the germ expansion, so
  `waldspurger2010_thm_7_9` does not depend on the witness.

* **Verified for `dim V = 2`** (`dim W = 1`, `r = 0`, e.g. `V` an anisotropic plane, where
  `so(V) ≠ 0`): the conclusion holds without the axiom for every `μG` and test function `f`, with
  witness `τ = μ_G(G) f` (`exists_thetaF_conclusion_aniso2`, given a self-dual measure on `so(V)`).

Not covered: `dim V ≥ 3`, where `SO(V)` is not commutative and there can be proper parabolics.
-/

noncomputable section
open MeasureTheory Topology Filter

namespace GSpinGGP

namespace Sanity

open LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {L : LuoDatum F}
  {ψ : NontrivialAddChar F}

theorem extV_zero : L.extV (0 : ↥L.soV → ℂ) = 0 := by
  funext X; unfold extV; split_ifs <;> rfl

theorem IN_zero_right (I : L.W1Input ψ) (θ : ↥L.soW → ℂ) (N : ℕ) : I.IN θ 0 N = 0 := by
  simp [W1Input.IN, W1Input.Ig, LuoDatum.Ig, fXi, extV_zero]

theorem IN_zero_left (I : L.W1Input ψ) (f : ↥L.soV → ℂ) (N : ℕ) : I.IN 0 f N = 0 := by
  simp [W1Input.IN, W1Input.Ig, LuoDatum.Ig]

theorem isVeryCuspidal_zero : L.IsVeryCuspidal 0 := by
  refine ⟨?_, fun FV _ X _ μ _ => ⟨integrable_zero _ _ _, by simp⟩⟩
  exact ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩

theorem isLieQuasiCharacter_zero_soV : IsLieQuasiCharacter L.SOV L.soV L.bV ψ 0 :=
  ⟨fun _ _ _ _ _ _ => rfl,
    fun _ _ => ⟨0, by simp, _, Filter.univ_mem, fun _ _ _ _ _ _ => by simp⟩⟩

theorem isThetaFW1_zero (μG : Measure ↥L.SOV) : L.IsThetaFW1 ψ μG 0 0 := by
  refine ⟨isLieQuasiCharacter_zero_soV, locallyIntegrable_zero, continuousOn_const,
    fun f' _ => ?_⟩
  simp [extV_zero]

/-- The axiom at `f = 0`: `I(θ, τ) = 0` for every `τ` representing the zero pairing. -/
theorem Igeom_eq_zero_of_f_zero (hV : IsNondeg L.QV) (hV2 : ¬ IsHypPlane L.QV) (I : L.W1Input ψ)
    {θ : ↥L.soW → ℂ} (hθ : IsLieQuasiCharacter L.SOW L.soW L.bW ψ θ) {τ : ↥L.soV → ℂ}
    (hτ : L.IsThetaFW1 ψ I.μG 0 τ) : I.Igeom θ τ = 0 := by
  have h := waldspurger2010_thm_7_9 L hV hV2 ψ I θ hθ 0 isVeryCuspidal_zero τ hτ
  rw [show I.IN θ 0 = fun _ => 0 from funext (IN_zero_right I θ)] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- The axiom at `θ = 0` (a quasi-character): `I(0, τ) = 0`. -/
theorem Igeom_zero_left (hV : IsNondeg L.QV) (hV2 : ¬ IsHypPlane L.QV) (I : L.W1Input ψ)
    (h0 : IsLieQuasiCharacter L.SOW L.soW L.bW ψ 0) {f : ↥L.soV → ℂ} (hf : L.IsVeryCuspidal f)
    {τ : ↥L.soV → ℂ} (hτ : L.IsThetaFW1 ψ I.μG f τ) : I.Igeom 0 τ = 0 := by
  have h := waldspurger2010_thm_7_9 L hV hV2 ψ I 0 h0 f hf τ hτ
  rw [show I.IN 0 f = fun _ => 0 from funext (IN_zero_left I f)] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end Sanity

end GSpinGGP

open Module
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace GSpinGGP.AxiomRedTeam
open GSpinGGP GSpinGGP.Sanity GSpinGGP.LuoDatum
variable {F : Type} [NontriviallyNormedField F] [PAdicField F]



instance w1_sub_EndW : Subsingleton (L0 (F := F)).EndW :=
  inferInstanceAs (Subsingleton (Module.End F (L0 (F := F)).W))

instance w1_sub_soW : Subsingleton ↥(L0 (F := F)).soW :=
  ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩

theorem w1_soV_val {X : (L0 (F := F)).EndV} (hX : X ∈ (L0 (F := F)).soV) : X = 0 :=
  L0_skew_eq_zero (F := F) (X := (X : Module.End F (L0 (F := F)).V)) hX

instance w1_sub_soV : Subsingleton ↥(L0 (F := F)).soV :=
  ⟨fun a b => Subtype.ext ((w1_soV_val a.2).trans (w1_soV_val b.2).symm)⟩

instance w1_sub_lieU : Subsingleton ↥(L0 (F := F)).lieU :=
  ⟨fun a b => Subtype.ext ((L0_skew_eq_zero (F := F) a.2.1).trans
    (L0_skew_eq_zero (F := F) b.2.1).symm)⟩

instance w1_sub_SOV : Subsingleton ↥(L0 (F := F)).SOV :=
  ⟨fun a b => Subtype.ext (Units.ext ((L0_SO_trivial (F := F) a.2).trans
    (L0_SO_trivial (F := F) b.2).symm))⟩

theorem w1_SOV_eq_one (g : ↥(L0 (F := F)).SOV) : g = 1 := Subsingleton.elim _ _

instance w1_sub_Ubar : Subsingleton ↥(L0 (F := F)).Ubar := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
instance w1_sub_Hbar : Subsingleton ↥(L0 (F := F)).Hbar' := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
instance w1_sub_UHbar : Subsingleton ↥(L0 (F := F)).UHbar :=
  ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩

instance w1_sub_coset : Subsingleton (CosetSpace (L0 (F := F)).UHbar.subtype) :=
  ⟨fun a b => by
    induction a using CosetSpace.ind; induction b using CosetSpace.ind
    congr 1; exact Subsingleton.elim _ _⟩

def q0 : CosetSpace (L0 (F := F)).UHbar.subtype := CosetSpace.mk _ 1

section
variable {ψ : NontrivialAddChar F} (J : (L0 (F := F)).W1Input ψ)

theorem w1_mu𝔥 : J.μ𝔥.real Set.univ = J.μH.real Set.univ := by
  obtain ⟨-, U, hU, hS⟩ := J.h𝔥
  have hsub : Set.univ ⊆ U := fun y _ => by
    rw [Subsingleton.elim y 0]; exact mem_of_mem_nhds hU
  rw [measureReal_def, measureReal_def, hS Set.univ MeasurableSet.univ hsub]
  congr 2
  ext h
  simp only [Set.mem_setOf_eq, Set.mem_univ, true_and, iff_true]
  refine ⟨0, ?_⟩
  have h1 : (((h : ↥(L0 (F := F)).SOV) : (L0 (F := F)).EndVˣ) : (L0 (F := F)).EndV) = 1 := by
    rw [w1_SOV_eq_one (h : ↥(L0 (F := F)).SOV)]; rfl
  rw [h1]
  rw [show (L0 (F := F)).ofV ((L0 (F := F)).extLie ((L0 (F := F)).asW
      ((0 : ↥(L0 (F := F)).soW) : (L0 (F := F)).EndW))) = 0 from map_zero (L0 (F := F)).extLie,
    expA_zero]

theorem w1_mu𝔲 : J.μ𝔲.real Set.univ = J.μU.real Set.univ := by
  obtain ⟨-, U, hU, hS⟩ := J.h𝔲
  have hsub : Set.univ ⊆ U := fun y _ => by
    rw [Subsingleton.elim y 0]; exact mem_of_mem_nhds hU
  rw [measureReal_def, measureReal_def, hS Set.univ MeasurableSet.univ hsub]
  congr 2
  ext u
  simp only [Set.mem_setOf_eq, Set.mem_univ, true_and, iff_true]
  refine ⟨0, ?_⟩
  have h1 : (((u : ↥(L0 (F := F)).SOV) : (L0 (F := F)).EndVˣ) : (L0 (F := F)).EndV) = 1 := by
    rw [w1_SOV_eq_one (u : ↥(L0 (F := F)).SOV)]; rfl
  rw [h1]
  simp [expA_zero]

theorem w1_muUH : J.μUH.real Set.univ = J.μU.real Set.univ * J.μH.real Set.univ := by
  haveI : Finite ↥(L0 (F := F)).UHbar := Finite.of_subsingleton
  have := J.μUH_prod (fun _ => 1) continuous_const
    (HasCompactSupport.intro' isCompact_univ isClosed_univ (fun x hx => (hx trivial).elim))
  simp only [integral_const, smul_eq_mul, mul_one] at this
  rw [this, mul_comm]

theorem w1_weil : J.μG.real Set.univ = J.m.real Set.univ * J.μUH.real Set.univ := by
  haveI : Finite ↥(L0 (F := F)).SOV := Finite.of_subsingleton
  have := J.hm (fun _ => 1) continuous_const
    (HasCompactSupport.intro' isCompact_univ isClosed_univ (fun x hx => (hx trivial).elim))
  simp only [integral_const, smul_eq_mul, mul_one] at this
  rw [this, mul_comm]

theorem w1_extV (f : ↥(L0 (F := F)).soV → ℂ) (X : (L0 (F := F)).EndV) (hX : X ∈ (L0 (F := F)).soV) :
    (L0 (F := F)).extV f X = f 0 := by
  unfold LuoDatum.extV
  rw [dif_pos hX]; congr 1; exact Subsingleton.elim _ _

theorem w1_Ig (θ : ↥(L0 (F := F)).soW → ℂ) (f : ↥(L0 (F := F)).soV → ℂ) (g : ↥(L0 (F := F)).SOV) :
    J.Ig θ f g = (J.μ𝔥.real Set.univ : ℂ) * ((J.μ𝔲.real Set.univ : ℂ) * (θ 0 * f 0)) := by
  unfold W1Input.Ig LuoDatum.Ig LuoDatum.fXi
  rw [integral_of_subsingleton _ _ 0, Complex.real_smul]
  congr 1
  rw [integral_of_subsingleton _ _ 0, Complex.real_smul]
  have hxi : (L0 (F := F)).xiArg J.ξc ((L0 (F := F)).asV ((0 : ↥(L0 (F := F)).lieU) : (L0 (F := F)).EndV)) = 0 := by
    unfold LuoDatum.xiArg
    exact Finset.sum_eq_zero (fun i _ => (Fin.elim0 i))
  rw [hxi, NontrivialAddChar.map_zero, mul_one]
  rw [w1_extV f _ (by
    rw [w1_SOV_eq_one g]
    simp only [ZeroMemClass.coe_zero, add_zero, map_zero]
    simp [LuoDatum.ofV]
    exact (L0 (F := F)).soV.zero_mem)]
  ring

/-- `I_N(θ, f) = κ_N(1) μ_G(G) θ(0) f(0)` at `L0`. -/
theorem w1_IN (θ : ↥(L0 (F := F)).soW → ℂ) (f : ↥(L0 (F := F)).soV → ℂ) (N : ℕ) :
    J.IN θ f N = (J.μG.real Set.univ : ℂ) * (θ 0 * f 0) *
      (L0 (F := F)).kappa J.ϖ J.R0 J.cZ N 1 := by
  unfold W1Input.IN
  rw [integral_of_subsingleton _ _ q0, Complex.real_smul, w1_Ig,
    w1_SOV_eq_one (CosetSpace.out _ q0), w1_weil, w1_muUH, w1_mu𝔥, w1_mu𝔲]
  push_cast; ring

end


section GenericGerm
variable {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [TopologicalSpace A]
  [IsModuleTopology F A]

/-- On a zero Lie algebra, every germ of every function at the only point is its value at `0`. -/
theorem germLie_of_subsingleton (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A) [hs : Subsingleton ↥𝔤]
    (b : LinearMap.BilinForm F A) (ψ : NontrivialAddChar F) (θ : ↥𝔤 → ℂ) {X : A} (hX : X ∈ 𝔤)
    (O : NilOrbit (lieGrpCentralizer G X) (lieCentralizer 𝔤 X)) :
    germLie G 𝔤 b ψ θ X O = θ 0 := by
  haveI hc : Subsingleton ↥(lieCentralizer 𝔤 X) :=
    ⟨fun a b => Subtype.ext (congrArg Subtype.val
      (Subsingleton.elim (α := ↥𝔤) ⟨(a : A), (mem_lieCentralizer.1 a.2).1⟩
        ⟨(b : A), (mem_lieCentralizer.1 b.2).1⟩) :)⟩
  haveI hc2 : ∀ Y, Subsingleton ↥(lieCentralizer (lieCentralizer 𝔤 X) Y) := fun Y =>
    ⟨fun a b => Subtype.ext (congrArg Subtype.val
      (Subsingleton.elim (α := ↥(lieCentralizer 𝔤 X))
        ⟨(a : A), (mem_lieCentralizer.1 a.2).1⟩ ⟨(b : A), (mem_lieCentralizer.1 b.2).1⟩) :)⟩
  haveI hO : Subsingleton (NilOrbit (lieGrpCentralizer G X) (lieCentralizer 𝔤 X)) := by
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
        have : a = b := Subtype.ext (congrArg Subtype.val
          (Subsingleton.elim (α := ↥(lieCentralizer 𝔤 X)) ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩) :)
        rw [this]
  have hreg : ∀ Z : ↥(lieCentralizer 𝔤 X), IsRegularSS (lieCentralizer 𝔤 X) (Z : A) := by
    intro Z
    have hZ : (Z : A) = 0 := congrArg Subtype.val (Subsingleton.elim Z 0)
    rw [hZ]
    exact ⟨isSS_zero F, ⟨fun a b => Subsingleton.elim _ _⟩⟩
  have hj : ∀ {Y : A}, Y ∈ lieCentralizer 𝔤 X → ∀ O',
      jHat (lieGrpCentralizer G X) (lieCentralizer 𝔤 X) b ψ O' Y = 1 := by
    intro Y hY O'
    rw [Subsingleton.elim O' (zeroOrbit _ _)]
    exact jHat_zeroOrbit_eq_one _ _ _ ψ ⟨_, isSelfDual_dirac_zero _ ψ⟩ hreg hY
  have hE : HasGermExpansionLie G 𝔤 b ψ θ X (fun _ => θ 0) := by
    refine ⟨Set.toFinite _, Set.univ, Filter.univ_mem, fun Y _ hY _ Z _ => ?_⟩
    rw [finsum_eq_single _ (zeroOrbit _ _) (fun O hO => (hO (Subsingleton.elim _ _)).elim),
      hj hY, mul_one, Subsingleton.elim Z 0]
  have hcoef : ∀ c, HasGermExpansionLie G 𝔤 b ψ θ X c → c O = θ 0 := by
    intro c hc'
    obtain ⟨-, ω, hω, h⟩ := hc'
    have h0 : (0 : A) ∈ lieCentralizer 𝔤 X := zero_mem _
    have := h 0 (mem_of_mem_nhds hω) h0 (hreg 0) ⟨X, hX⟩ (by simp)
    rw [finsum_eq_single _ O (fun O' hO' => (hO' (Subsingleton.elim _ _)).elim), hj h0, mul_one,
      Subsingleton.elim (⟨X, hX⟩ : ↥𝔤) 0] at this
    exact this.symm
  have hreg' : O ∈ NilReg (lieGrpCentralizer G X) (lieCentralizer 𝔤 X) := by
    refine ⟨(Quotient.out O).2.1, (Quotient.out O).2.2, ?_⟩
    unfold lieRank
    simp only [Module.finrank_zero_of_subsingleton, ciInf_const]
  unfold germLie
  rw [ite_eq_left (by exact hreg'), dite_eq_left ⟨_, hE⟩]
  exact hcoef _ (Exists.choose_spec ⟨_, hE⟩)

end GenericGerm

section Geom
variable {ψ : NontrivialAddChar F}

instance w1_sub_EndWu : Subsingleton (L0 (F := F)).EndWˣ :=
  ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩

theorem w1_cTheta (θ : ↥(L0 (F := F)).soW → ℂ) : (L0 (F := F)).cThetaW ψ θ 0 = θ 0 :=
  germLie_of_subsingleton _ _ _ ψ θ (zero_mem _) _

theorem w1_cF (τ : ↥(L0 (F := F)).soV → ℂ) : (L0 (F := F)).cFW ψ τ 0 = τ 0 :=
  germLie_of_subsingleton _ _ _ ψ τ (Eq.subst (motive := fun x => x ∈ (L0 (F := F)).soV)
    (map_zero (L0 (F := F)).extLie).symm (L0 (F := F)).soV.zero_mem) _

theorem w1_aniso : (L0 (F := F)).anisoDim ((L0 (F := F)).V2sub 0) = 1 := by
  have htop : (L0 (F := F)).V2sub 0 = ⊤ := by
    unfold LuoDatum.V2sub
    rw [show LinearMap.ker ((L0 (F := F)).asW 0) = ⊤ from LinearMap.ker_zero, Submodule.prod_top]
  unfold LuoDatum.anisoDim
  rw [htop, finrank_top, L0_finrank_V]
  rw [wittIndex_eq_zero_of_anisotropic]
  intro v hv
  have h0 : ((v : (L0 (F := F)).V).2 0) * ((v : (L0 (F := F)).V).2 0) = 0 := by
    rw [← L0_QV_apply]; exact hv
  have h1 : (v : (L0 (F := F)).V).2 0 = 0 := mul_self_eq_zero.mp h0
  apply Subtype.ext
  rw [L0_line (F := F) (v : (L0 (F := F)).V), h1, zero_smul]
  rfl

theorem w1_isW1Elt : (L0 (F := F)).IsW1Elt 0 := by
  refine ⟨zero_mem _, isSS_zero F, fun a _ b _ => Subsingleton.elim _ _, ?_, ?_⟩
  · haveI : Finite ↥((L0 (F := F)).torusH 0) := Finite.of_subsingleton
    infer_instance
  · unfold LuoDatum.Cond4
    rw [if_neg (by rw [L0_finrank_V]; decide)]
    exact w1_aniso

instance : Subsingleton (L0 (F := F)).W1Torus :=
  ⟨fun a b => Subtype.ext (Subsingleton.elim (α := Subgroup (L0 (F := F)).EndWˣ) _ _)⟩

def w1Torus0 : (L0 (F := F)).W1Torus := ⟨_, 0, w1_isW1Elt, rfl⟩

instance : Subsingleton (L0 (F := F)).W1Class := by
  refine ⟨fun a b => ?_⟩
  induction a using Quot.ind
  induction b using Quot.ind
  congr 1
  exact Subsingleton.elim _ _

theorem w1_weyl (T : Subgroup (L0 (F := F)).EndWˣ) : (L0 (F := F)).weylW1 T = 1 := by
  unfold LuoDatum.weylW1
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨1⟩⟩
  induction a using QuotientGroup.induction_on
  induction b using QuotientGroup.induction_on
  congr 1
  exact Subsingleton.elim _ _

instance w1_sub_lieTorus (T : Subgroup (L0 (F := F)).EndWˣ) :
    Subsingleton ↥((L0 (F := F)).lieTorusW T) :=
  ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩

theorem w1_muT (J : (L0 (F := F)).W1Input ψ) (T : (L0 (F := F)).W1Torus) :
    (J.μT T).real Set.univ = 1 := by
  have h := J.hμT T
  letI : MeasurableSpace ↥T.1 := borel _
  haveI : BorelSpace ↥T.1 := ⟨rfl⟩
  obtain ⟨-, U, hU, hS⟩ := h
  have hsub : Set.univ ⊆ U := fun y _ => by
    rw [Subsingleton.elim y 0]; exact mem_of_mem_nhds hU
  haveI : Finite ↥T.1 := Finite.of_subsingleton
  have e := hS Set.univ MeasurableSet.univ hsub
  have hset : {t : ↥T.1 | ∃ X ∈ (Set.univ : Set ↥((L0 (F := F)).lieTorusW T.1)),
      ((t : (L0 (F := F)).EndWˣ) : (L0 (F := F)).EndW) = expA F (X : (L0 (F := F)).EndW)} =
      Set.univ := by
    ext t
    simp only [Set.mem_univ, true_and, iff_true]
    refine ⟨0, ?_⟩
    exact Subsingleton.elim _ _
  rw [hset] at e
  rw [measureReal_def, e]
  have := probHaar_real_univ ↥T.1
  rwa [measureReal_def] at this

theorem w1_isNat (T : Subgroup (L0 (F := F)).EndWˣ) : (L0 (F := F)).IsNatW T 0 := by
  refine ⟨zero_mem _, Subsingleton.elim _ _, ?_⟩
  rw [charpoly_eq_one_of_subsingleton]
  exact squarefree_one

theorem w1_weylDisc : weylDiscLie (L0 (F := F)).soW 0 = 1 := by
  unfold weylDiscLie
  rw [dite_eq_left (fun Y _ => by simp)]
  haveI : Subsingleton ↥(L0 (F := F)).soW.toSubmodule :=
    inferInstanceAs (Subsingleton ↥(L0 (F := F)).soW)
  rw [charpoly_eq_one_of_subsingleton, Polynomial.trailingCoeff, Polynomial.natTrailingDegree_one,
    AddMonoidAlgebra.coeff_one_zero, absF_one']

/-- `I(θ, τ) = θ(0) τ(0)` at `L0`, for every `W1Input`. -/
theorem w1_Igeom (J : (L0 (F := F)).W1Input ψ) (θ : ↥(L0 (F := F)).soW → ℂ)
    (τ : ↥(L0 (F := F)).soV → ℂ) : J.Igeom θ τ = θ 0 * τ 0 := by
  unfold W1Input.Igeom LuoDatum.Igeom
  have hsingle := tsum_eq_single (L := SummationFilter.unconditional (L0 (F := F)).W1Class)
    (f := fun c : (L0 (F := F)).W1Class =>
      (((L0 (F := F)).weylW1 (Quot.out c).1 : ℂ))⁻¹ *
        ∫ Y : ↥((L0 (F := F)).lieTorusW (Quot.out c).1),
          (L0 (F := F)).geomIntegrand ψ θ τ (Quot.out c).1 Y ∂J.μT (Quot.out c))
    (Quot.mk _ w1Torus0) fun c hc => (hc (Subsingleton.elim _ _)).elim
  rw [hsingle]
  rw [w1_weyl, Nat.cast_one, inv_one, one_mul, integral_of_subsingleton _ _ 0, w1_muT, one_smul]
  unfold LuoDatum.geomIntegrand
  rw [ZeroMemClass.coe_zero, if_pos (w1_isNat _), w1_weylDisc, w1_cTheta, w1_cF]
  have hr : (L0 (F := F)).r = 0 := rfl
  simp [hr]

/-- `τ(0) = μ_G(G) f(0)` at `L0`. -/
theorem w1_tau (μG : Measure ↥(L0 (F := F)).SOV) (f τ : ↥(L0 (F := F)).soV → ℂ)
    (hτ : (L0 (F := F)).IsThetaFW1 ψ μG f τ) : τ 0 = (μG.real Set.univ : ℂ) * f 0 := by
  haveI : Finite ↥(L0 (F := F)).soV := Finite.of_subsingleton
  have h := hτ.2.2.2 (fun _ => 1) ⟨IsLocallyConstant.const 1,
    HasCompactSupport.intro' isCompact_univ isClosed_univ (fun x hx => (hx trivial).elim)⟩
  have hsd : selfDualHaar (L0 (F := F)).soV (L0 (F := F)).bV ψ = Measure.dirac 0 :=
    selfDualMeasure_eq_dirac_zero _ ψ
  rw [hsd, integral_of_subsingleton _ _ 0, integral_of_subsingleton _ _ 1] at h
  rw [integral_of_subsingleton _ _ 0] at h
  rw [w1_extV f _ (by rw [w1_SOV_eq_one 1]; simp)] at h
  simp at h
  rw [h]

end Geom

section Kappa
variable {ψ : NontrivialAddChar F} (J : (L0 (F := F)).W1Input ψ)

theorem w1_zV0_mem : (L0 (F := F)).zV 0 ∈ (L0 (F := F)).V0sub :=
  Submodule.mem_prod.2 ⟨Submodule.mem_top, Submodule.mem_span_singleton_self _⟩

theorem w1_V0_aniso (v : ↥(L0 (F := F)).V0sub)
    (hv : ((L0 (F := F)).QV.comp (L0 (F := F)).V0sub.subtype) v = 0) : v = 0 := by
  have h0 : ((v : (L0 (F := F)).V).2 0) * ((v : (L0 (F := F)).V).2 0) = 0 := by
    rw [← L0_QV_apply]; exact hv
  have h1 : (v : (L0 (F := F)).V).2 0 = 0 := mul_self_eq_zero.mp h0
  apply Subtype.ext
  rw [L0_line (F := F) (v : (L0 (F := F)).V), h1, zero_smul]
  rfl

/-- At `L0` the special lattice `R₀` contains `ϖ^N z₀` for `N` large. -/
theorem w1_R0_eventually : ∀ᶠ N : ℕ in atTop,
    (J.ϖ ^ N • (⟨_, w1_zV0_mem⟩ : ↥(L0 (F := F)).V0sub)) ∈ J.R0 := by
  obtain ⟨Uan, n, w, c, hanis, hgram, horth, hspan, hc, hR⟩ := J.hR0
  set Q := (L0 (F := F)).QV.comp (L0 (F := F)).V0sub.subtype with hQ
  have hn : n = 0 := by
    by_contra hn
    have h1 : (1 : ℤ) ≤ |(1 : ℤ)| := by simp
    have h2 : |(1 : ℤ)| ≤ n := by simp; omega
    have h3 : (1 : ℤ) ≤ |(-1 : ℤ)| := by simp
    have h4 : |(-1 : ℤ)| ≤ n := by simp; omega
    have e11 := hgram 1 1 h1 h2 h1 h2
    have e1m := hgram 1 (-1) h1 h2 h3 h4
    rw [if_neg (by norm_num), QuadraticMap.associated_eq_self_apply] at e11
    have hw : w 1 = 0 := w1_V0_aniso _ e11
    rw [if_pos (by norm_num), hw, map_zero, LinearMap.zero_apply] at e1m
    exact zero_ne_one e1m
  subst hn
  have hUan : Uan = ⊤ := by
    have hset : {i : ℤ | 1 ≤ |i| ∧ |i| ≤ ((0 : ℕ) : ℤ)} = ∅ := by
      ext i; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; push_cast at h2; omega
    rw [hset, Set.image_empty, Submodule.span_empty, bot_sup_eq] at hspan
    exact hspan
  set z : ↥(L0 (F := F)).V0sub := ⟨_, w1_zV0_mem⟩
  obtain ⟨hpos, hlt, -⟩ := J.hϖ
  have hcpos : 0 < absF J.ϖ ^ c := zpow_pos hpos c
  have ht : Tendsto (fun N : ℕ => absF J.ϖ ^ (2 * N) * absF (⅟(2 : F) * Q z)) atTop
      (𝓝 (0 * absF (⅟(2 : F) * Q z))) := by
    refine Tendsto.mul_const _ ?_
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (absF_nonneg J.ϖ) hlt
    exact this.comp (tendsto_id.const_mul_atTop' (by norm_num : (0 : ℕ) < 2))
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hcpos)] with N hN
  rw [hR]
  refine ⟨Fin.elim0, Fin.elim0, J.ϖ ^ N • z, fun i => i.elim0, fun i => i.elim0,
    by rw [hUan]; exact Submodule.mem_top, ?_, by simp⟩
  rw [QuadraticMap.map_smul, smul_eq_mul, ← mul_assoc, mul_comm (⅟(2 : F)), mul_assoc,
    absF_mul, ← pow_add, absF_pow, ← two_mul]
  exact hN.le

/-- `κ_N(1) = 1` for `N` large at `L0`. -/
theorem w1_kappa_eventually : ∀ᶠ N : ℕ in atTop,
    (L0 (F := F)).kappa J.ϖ J.R0 J.cZ N 1 = 1 := by
  filter_upwards [w1_R0_eventually J] with N hN
  have hϖ0 : J.ϖ ≠ 0 := fun h => by
    have := J.hϖ.1; rw [h, absF_zero] at this; exact lt_irrefl _ this
  unfold LuoDatum.kappa
  rw [if_pos]
  refine ⟨1, ⟨(SOu (L0 (F := F)).QV).one_mem, fun k hk => (Nat.not_lt_zero k hk).elim,
    fun v _ => by
      show v - v ∈ _
      rw [sub_self]; exact zero_mem _⟩, 1, ⟨(L0 (F := F)).SOV.one_mem, fun v _ => rfl,
    fun i h1 h2 => by exfalso; have : (L0 (F := F)).r = 0 := rfl; rw [this] at h2; push_cast at h2; omega⟩,
    1, ⟨(L0 (F := F)).SOV.one_mem, fun v _ => rfl, _, hN, ?_⟩,
    1, ⟨(L0 (F := F)).SOV.one_mem, by
      show (fun v => v) '' _ = _
      exact Set.image_id' _⟩, by simp⟩
  show (L0 (F := F)).zV 0 = J.ϖ ^ (-(N : ℤ)) • (J.ϖ ^ N • (L0 (F := F)).zV 0)
  rw [smul_smul, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hϖ0), one_smul]

/-- **Both sides of `waldspurger2010_thm_7_9` at `L0` (W = 0, V a line)**, without the axiom:
`I_N(θ, f) → μ_G(G) θ(0) f(0) = I(θ, τ)` for every `W1Input`, every `θ`, `f`, and every `τ`
satisfying `IsThetaFW1`. -/
theorem w1_conclusion_L0 (θ : ↥(L0 (F := F)).soW → ℂ) (f τ : ↥(L0 (F := F)).soV → ℂ)
    (hτ : (L0 (F := F)).IsThetaFW1 ψ J.μG f τ) :
    Tendsto (J.IN θ f) atTop (𝓝 (J.Igeom θ τ)) := by
  rw [w1_Igeom, w1_tau J.μG f τ hτ]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [w1_kappa_eventually J] with N hN
  rw [w1_IN, hN]; ring

end Kappa

section Hyps
variable {ψ : NontrivialAddChar F}

/-- Every function on a zero Lie algebra is a quasi-character. -/
theorem isLieQC_of_subsingleton {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A]
    [TopologicalSpace A] [IsModuleTopology F A] (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A)
    [Subsingleton ↥𝔤] (b : LinearMap.BilinForm F A) (θ : ↥𝔤 → ℂ) :
    IsLieQuasiCharacter G 𝔤 b ψ θ := by
  refine ⟨fun _ _ Y Z _ _ => congrArg θ (Subsingleton.elim _ _), fun X _ => ?_⟩
  have hX : (X : A) = 0 := congrArg Subtype.val (Subsingleton.elim X 0)
  -- the expansion `c ≡ θ 0` from the generic germ lemma's proof
  haveI hc : Subsingleton ↥(lieCentralizer 𝔤 (X : A)) :=
    ⟨fun a b => Subtype.ext (congrArg Subtype.val
      (Subsingleton.elim (α := ↥𝔤) ⟨(a : A), (mem_lieCentralizer.1 a.2).1⟩
        ⟨(b : A), (mem_lieCentralizer.1 b.2).1⟩) :)⟩
  haveI hO : Subsingleton (NilOrbit (lieGrpCentralizer G (X : A)) (lieCentralizer 𝔤 (X : A))) := by
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
        have : a = b := Subtype.ext (congrArg Subtype.val
          (Subsingleton.elim (α := ↥(lieCentralizer 𝔤 (X : A))) ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩) :)
        rw [this]
  haveI hc2 : ∀ Y, Subsingleton ↥(lieCentralizer (lieCentralizer 𝔤 (X : A)) Y) := fun Y =>
    ⟨fun a b => Subtype.ext (congrArg Subtype.val
      (Subsingleton.elim (α := ↥(lieCentralizer 𝔤 (X : A)))
        ⟨(a : A), (mem_lieCentralizer.1 a.2).1⟩ ⟨(b : A), (mem_lieCentralizer.1 b.2).1⟩) :)⟩
  have hreg : ∀ Z : ↥(lieCentralizer 𝔤 (X : A)), IsRegularSS (lieCentralizer 𝔤 (X : A)) (Z : A) := by
    intro Z
    have hZ : (Z : A) = 0 := congrArg Subtype.val (Subsingleton.elim Z 0)
    rw [hZ]
    exact ⟨isSS_zero F, ⟨fun a b => Subsingleton.elim _ _⟩⟩
  refine ⟨fun _ => θ 0, Set.toFinite _, Set.univ, Filter.univ_mem, fun Y _ hY _ Z _ => ?_⟩
  rw [finsum_eq_single _ (zeroOrbit _ _) (fun O hO => (hO (Subsingleton.elim _ _)).elim),
    jHat_zeroOrbit_eq_one _ _ _ ψ ⟨_, isSelfDual_dirac_zero _ ψ⟩ hreg hY, mul_one,
    Subsingleton.elim Z 0]

/-- At `L0` every test function is very cuspidal (there is no proper parabolic). -/
theorem w1_isVeryCuspidal (f : ↥(L0 (F := F)).soV → ℂ) (hf : IsTestFn f) :
    (L0 (F := F)).IsVeryCuspidal f := by
  refine ⟨hf, fun FV hFV => ?_⟩
  exfalso
  obtain ⟨g, hg, hne⟩ := hFV
  apply hne
  intro i
  have h1 : (L0 (F := F)).asV ((g : (L0 (F := F)).EndVˣ) : (L0 (F := F)).EndV) = 1 :=
    L0_SO_trivial (F := F) hg
  rw [h1]
  rintro x ⟨y, hy, rfl⟩
  exact hy

/-- At `L0`, `τ ≡ μ_G(G) f(0)` satisfies `IsThetaFW1` for every `f`. -/
theorem w1_isThetaFW1 (μG : Measure ↥(L0 (F := F)).SOV) (f : ↥(L0 (F := F)).soV → ℂ) :
    (L0 (F := F)).IsThetaFW1 ψ μG f (fun _ => (μG.real Set.univ : ℂ) * f 0) := by
  have hsd : selfDualHaar (L0 (F := F)).soV (L0 (F := F)).bV ψ = Measure.dirac 0 :=
    selfDualMeasure_eq_dirac_zero _ ψ
  refine ⟨isLieQC_of_subsingleton _ _ _ _, by rw [hsd]; exact (integrable_const _).locallyIntegrable,
    continuousOn_const, fun f' _ => ?_⟩
  rw [hsd, integral_of_subsingleton _ _ 0, integral_of_subsingleton _ _ 1,
    integral_of_subsingleton _ _ 0]
  rw [w1_extV f _ (by rw [w1_SOV_eq_one 1]; simp)]
  simp; ring

end Hyps

/-! ## `waldspurger2010_lemme_6_1_exists_thetaF` -/

section ExistsTheta
variable {ψ : NontrivialAddChar F}

/-- `V` is nondegenerate at `L0`. -/
theorem L0_nondeg_QV : IsNondeg (L0 (F := F)).QV := (toyD (F := F)).nondeg_QV

/-- `V` (a line) is not a hyperbolic plane at `L0`. -/
theorem L0_not_isHypPlane_QV : ¬ IsHypPlane (L0 (F := F)).QV := fun h => by
  have h1 := h.1
  rw [L0_finrank_V] at h1
  exact absurd h1 (by norm_num)

/-- **(V) The conclusion of `waldspurger2010_lemme_6_1_exists_thetaF` at `L0`, without the
axiom**, for every measure `μG` and every `f` (the hypotheses are satisfiable there:
`L0_nondeg_QV`, `L0_not_isHypPlane_QV`, `w1_isVeryCuspidal`). -/
theorem exists_thetaF_conclusion_L0 (μG : Measure ↥(L0 (F := F)).SOV)
    (f : ↥(L0 (F := F)).soV → ℂ) : ∃ τ, (L0 (F := F)).IsThetaFW1 ψ μG f τ :=
  ⟨_, w1_isThetaFW1 μG f⟩

/-- **(P) The `τ` that the axiom gives at `L0` is pinned**: `τ(0) = μ_G(G) f(0)` (`w1_tau`), the
value of `θ_f(0)` for `G = 1` (the orbital integral of `f` at `0`).  The pinning holds for every
witness (`w1_tau`); the axiom only supplies existence. -/
theorem exists_thetaF_pinned_L0 (μG : Measure ↥(L0 (F := F)).SOV) (hμG : μG.IsHaarMeasure)
    (f : ↥(L0 (F := F)).soV → ℂ) (hf : IsTestFn f) :
    ∃ τ, (L0 (F := F)).IsThetaFW1 ψ μG f τ ∧ τ 0 = (μG.real Set.univ : ℂ) * f 0 := by
  obtain ⟨τ, hτ⟩ := waldspurger2010_lemme_6_1_exists_thetaF (L0 (F := F)) L0_nondeg_QV
    L0_not_isHypPlane_QV ψ μG hμG f (w1_isVeryCuspidal f hf)
  exact ⟨τ, hτ, w1_tau μG f τ hτ⟩

/-- **(C) With `waldspurger2010_thm_7_9` at `L0`**: the `τ` of the axiom, fed to Thm 7.9, gives
the limit `θ(0) μ_G(G) f(0)`, the value computed without either axiom (`w1_conclusion_L0`,
`w1_Igeom`, `w1_tau`). -/
theorem exists_thetaF_with_thm_7_9_L0 (J : (L0 (F := F)).W1Input ψ)
    (θ : ↥(L0 (F := F)).soW → ℂ) (hθ : IsLieQuasiCharacter (L0 (F := F)).SOW (L0 (F := F)).soW
      (L0 (F := F)).bW ψ θ)
    (f : ↥(L0 (F := F)).soV → ℂ) (hf : IsTestFn f) :
    ∃ τ, Tendsto (J.IN θ f) atTop (𝓝 (J.Igeom θ τ)) ∧
      J.Igeom θ τ = θ 0 * ((J.μG.real Set.univ : ℂ) * f 0) := by
  obtain ⟨τ, hτ⟩ := waldspurger2010_lemme_6_1_exists_thetaF (L0 (F := F)) L0_nondeg_QV
    L0_not_isHypPlane_QV ψ J.μG J.μG_haar f (w1_isVeryCuspidal f hf)
  exact ⟨τ, waldspurger2010_thm_7_9 (L0 (F := F)) L0_nondeg_QV L0_not_isHypPlane_QV ψ J θ hθ f
    (w1_isVeryCuspidal f hf) τ hτ, by rw [w1_Igeom, w1_tau J.μG f τ hτ]⟩

/-- **(C) `f = 0` on any Luo datum, with `waldspurger2010_thm_7_9`**: the `τ` the axiom gives for
`f = 0` has `I(θ, τ) = 0` (as `τ = 0`, which also satisfies `IsThetaFW1`, `isThetaFW1_zero`). -/
theorem exists_thetaF_zero {L : LuoDatum F} (hV : IsNondeg L.QV) (hV2 : ¬ IsHypPlane L.QV)
    (I : L.W1Input ψ) {θ : ↥L.soW → ℂ} (hθ : IsLieQuasiCharacter L.SOW L.soW L.bW ψ θ) :
    ∃ τ, L.IsThetaFW1 ψ I.μG 0 τ ∧ I.Igeom θ τ = 0 := by
  obtain ⟨τ, hτ⟩ := waldspurger2010_lemme_6_1_exists_thetaF L hV hV2 ψ I.μG I.μG_haar 0
    isVeryCuspidal_zero
  exact ⟨τ, hτ, Igeom_eq_zero_of_f_zero hV hV2 I hθ hτ⟩

end ExistsTheta

/-! ## `waldspurger2010_lemme_6_1_exists_thetaF` on an orthogonal plane

For `dim V = 2` the group `SO(V)` commutes with `so(V)`, every `X ∈ so(V)` is semisimple, and the
conclusion of the axiom holds with `τ = μ_G(G) f`, without the axiom. -/

namespace Plane

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {Q : QuadraticForm K V} {e₁ e₂ : V}

/-- Orthogonal anisotropic vectors `e₁, e₂` of a plane form a basis. -/
theorem plane_exists_basis (hdim : finrank K V = 2) (h12 : bform Q e₁ e₂ = 0)
    (h1 : bform Q e₁ e₁ ≠ 0) (h2 : bform Q e₂ e₂ ≠ 0) :
    ∃ b : Basis (Fin 2) K V, b 0 = e₁ ∧ b 1 = e₂ := by
  have h21 : bform Q e₂ e₁ = 0 := by rw [QuadraticMap.associated_isSymm]; exact h12
  have hli : LinearIndependent K ![e₁, e₂] := by
    rw [LinearIndependent.pair_iff]
    intro a c hac
    have k1 := congrArg (fun w => bform Q w e₁) hac
    have k2 := congrArg (fun w => bform Q w e₂) hac
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h12,
      h21, map_zero, LinearMap.zero_apply, mul_zero, add_zero, zero_add] at k1 k2
    exact ⟨(mul_eq_zero.1 k1).resolve_right h1, (mul_eq_zero.1 k2).resolve_right h2⟩
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim]), by simp, by simp⟩

/-- Coordinates in an orthogonal basis `e₁, e₂` of a plane. -/
theorem plane_decomp (hdim : finrank K V = 2) (h12 : bform Q e₁ e₂ = 0)
    (h1 : bform Q e₁ e₁ ≠ 0) (h2 : bform Q e₂ e₂ ≠ 0) (v : V) :
    v = (bform Q v e₁ / bform Q e₁ e₁) • e₁ + (bform Q v e₂ / bform Q e₂ e₂) • e₂ := by
  have h21 : bform Q e₂ e₁ = 0 := by rw [QuadraticMap.associated_isSymm]; exact h12
  obtain ⟨b, hb0, hb1⟩ := plane_exists_basis hdim h12 h1 h2
  have hv := b.sum_repr v
  rw [Fin.sum_univ_two, hb0, hb1] at hv
  set a := b.repr v 0
  set c := b.repr v 1
  have k1 : bform Q v e₁ = a * bform Q e₁ e₁ := by
    rw [← hv]; simp [h21]
  have k2 : bform Q v e₂ = c * bform Q e₂ e₂ := by
    rw [← hv]; simp [h12]
  rw [k1, k2, mul_div_cancel_right₀ _ h1, mul_div_cancel_right₀ _ h2, hv]

section
variable (hdim : finrank K V = 2) (h12 : bform Q e₁ e₂ = 0)
    (h1 : bform Q e₁ e₁ ≠ 0) (h2 : bform Q e₂ e₂ ≠ 0)
include hdim h12 h1 h2

/-- Linear maps of the plane agreeing on `e₁, e₂` are equal. -/
theorem plane_ext {T S : V →ₗ[K] V} (k1 : T e₁ = S e₁) (k2 : T e₂ = S e₂) : T = S := by
  ext v
  rw [plane_decomp hdim h12 h1 h2 v, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    k1, k2]

/-- `b(Xx, y) = -b(x, Xy)` for a skew map `X`. -/
theorem bform_skew {X : V →ₗ[K] V} (hX : X ∈ skewAdjointLieSubalgebra (bform Q)) (x y : V) :
    bform Q (X x) y = - bform Q x (X y) := by
  have := hX x y
  simpa using this

omit hdim h12 h1 h2 in
/-- `b(Xx, x) = 0` for a skew map `X`. -/
theorem bform_skew_self {X : V →ₗ[K] V} (hX : X ∈ skewAdjointLieSubalgebra (bform Q)) (x : V) :
    bform Q (X x) x = 0 := by
  have h := hX x x
  simp only [LinearMap.neg_apply] at h
  rw [QuadraticMap.associated_isSymm] at h
  have h2' : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have : (2 : K) * bform Q x (X x) = 0 := by linear_combination h
  rw [QuadraticMap.associated_isSymm]
  exact (mul_eq_zero.1 this).resolve_left h2'

/-- A skew map of an orthogonal plane is antidiagonal. -/
theorem plane_skew {X : V →ₗ[K] V} (hX : X ∈ skewAdjointLieSubalgebra (bform Q)) :
    X e₁ = (bform Q (X e₁) e₂ / bform Q e₂ e₂) • e₂ ∧
      X e₂ = (bform Q (X e₂) e₁ / bform Q e₁ e₁) • e₁ ∧
      bform Q (X e₁) e₂ = - bform Q (X e₂) e₁ := by
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [plane_decomp hdim h12 h1 h2 (X e₁)]
    rw [bform_skew_self hX, zero_div, zero_smul, zero_add]
  · conv_lhs => rw [plane_decomp hdim h12 h1 h2 (X e₂)]
    rw [bform_skew_self hX, zero_div, zero_smul, add_zero]
  · rw [bform_skew hdim h12 h1 h2 hX, QuadraticMap.associated_isSymm]

/-- Two skew maps of an orthogonal plane commute. -/
theorem plane_skew_commute {X Y : V →ₗ[K] V} (hX : X ∈ skewAdjointLieSubalgebra (bform Q))
    (hY : Y ∈ skewAdjointLieSubalgebra (bform Q)) : X * Y = Y * X := by
  obtain ⟨x1, x2, hx⟩ := plane_skew hdim h12 h1 h2 hX
  obtain ⟨y1, y2, hy⟩ := plane_skew hdim h12 h1 h2 hY
  set α := bform Q e₁ e₁
  set β := bform Q e₂ e₂
  set l := bform Q (X e₁) e₂
  set m := bform Q (X e₂) e₁
  set l' := bform Q (Y e₁) e₂
  set m' := bform Q (Y e₂) e₁
  have key : l' / β * (m / α) = l / β * (m' / α) := by
    field_simp
    linear_combination l' * hx - l * hy
  refine plane_ext hdim h12 h1 h2 ?_ ?_
  · simp only [mul_apply_eq_comp]
    rw [y1, map_smul, x2, x1, map_smul, y2, smul_smul, smul_smul, key]
  · simp only [mul_apply_eq_comp]
    rw [y2, map_smul, x1, x2, map_smul, y1, smul_smul, smul_smul]
    congr 1; linear_combination key.symm

/-- The square of a skew map of an orthogonal plane is a scalar, nonzero if the map is. -/
theorem plane_skew_sq {X : V →ₗ[K] V} (hX : X ∈ skewAdjointLieSubalgebra (bform Q)) :
    ∃ c : K, X * X = c • 1 ∧ (c = 0 → X = 0) := by
  obtain ⟨x1, x2, hx⟩ := plane_skew hdim h12 h1 h2 hX
  set α := bform Q e₁ e₁
  set β := bform Q e₂ e₂
  set l := bform Q (X e₁) e₂
  set m := bform Q (X e₂) e₁
  refine ⟨l / β * (m / α), plane_ext hdim h12 h1 h2 ?_ ?_, fun hc => ?_⟩
  · simp only [mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self]
    rw [x1, map_smul, x2, smul_smul]
  · simp only [mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self]
    rw [x2, map_smul, x1, smul_smul, mul_comm]
  · have hlm : l = 0 ∧ m = 0 := by
      rcases mul_eq_zero.1 hc with h | h
      · have hl : l = 0 := by simpa [div_eq_zero_iff, h2] using h
        refine ⟨hl, ?_⟩
        linear_combination hx - hl
      · have hm : m = 0 := by simpa [div_eq_zero_iff, h1] using h
        refine ⟨?_, hm⟩
        have : l = 0 := by rw [hx, hm, neg_zero]
        exact this
    refine plane_ext hdim h12 h1 h2 ?_ ?_
    · rw [x1, hlm.1]; simp
    · rw [x2, hlm.2]; simp

/-- A determinant-one isometry of an orthogonal plane commutes with every skew map. -/
theorem plane_isometry_commute {X R : V →ₗ[K] V} (hX : X ∈ skewAdjointLieSubalgebra (bform Q))
    (hR : ∀ v, Q (R v) = Q v) (hdet : LinearMap.det R = 1) : R * X = X * R := by
  have hRB : ∀ x y, bform Q (R x) (R y) = bform Q x y := fun x y => by
    simp only [QuadraticMap.associated_apply, ← map_add, hR]
  have h21 : bform Q e₂ e₁ = 0 := by rw [QuadraticMap.associated_isSymm]; exact h12
  obtain ⟨x1, x2, hx⟩ := plane_skew hdim h12 h1 h2 hX
  set α := bform Q e₁ e₁
  set β := bform Q e₂ e₂
  set l := bform Q (X e₁) e₂
  set m := bform Q (X e₂) e₁
  have r1 := plane_decomp hdim h12 h1 h2 (R e₁)
  have r2 := plane_decomp hdim h12 h1 h2 (R e₂)
  set p := bform Q (R e₁) e₁ / α
  set s := bform Q (R e₁) e₂ / β
  set q := bform Q (R e₂) e₁ / α
  set t := bform Q (R e₂) e₂ / β
  have E1 : p * p * α + s * s * β = α := by
    have := hRB e₁ e₁
    rw [r1] at this
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h12,
      h21, mul_zero, add_zero, zero_add] at this
    linear_combination this
  have E2 : p * q * α + s * t * β = 0 := by
    have := hRB e₁ e₂
    rw [r1, r2, h12] at this
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h12,
      h21, mul_zero, add_zero, zero_add] at this
    linear_combination this
  obtain ⟨b, hb0, hb1⟩ := plane_exists_basis hdim h12 h1 h2
  have hD : p * t - q * s = 1 := by
    rw [← hdet, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, hb0, hb1]
    rw [r1, r2, ← hb0, ← hb1]
    simp
  have hpt : p = t := mul_left_cancel₀ h1 (by linear_combination (-α * p) * hD + t * E1 - s * E2)
  have hsq : β * s + α * q = 0 := by linear_combination (-β * s) * hD + p * E2 - q * E1
  refine plane_ext hdim h12 h1 h2 ?_ ?_ <;> clear_value p s q t l m α β
  · simp only [mul_apply_eq_comp]
    rw [x1, map_smul, r1, r2, map_add, map_smul, map_smul, x1, x2]
    match_scalars
    · field_simp
      linear_combination (q * α) * hx - m * hsq
    · rw [hpt]; ring
  · simp only [mul_apply_eq_comp]
    rw [x2, map_smul, r1, r2, map_add, map_smul, map_smul, x1, x2]
    match_scalars
    · rw [hpt]; ring
    · field_simp
      linear_combination (-(q * α)) * hx + m * hsq
end

end Plane

section Aniso2
variable {ψ : NontrivialAddChar F} {L : LuoDatum F}

/-- For `dim W = 1`, `b(w, w) ≠ 0` for `w = (1)` (`W` is nondegenerate). -/
theorem aniso2_bformW (hm : L.m = 1) : bform L.QW (fun _ => (1 : F)) (fun _ => 1) ≠ 0 := by
  intro h
  have hw := (isNondeg_iff L.QW).1 L.nondeg (fun _ => (1 : F)) fun y => by
    have hy : y = y ⟨0, by omega⟩ • (fun _ => (1 : F)) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      exact congrArg y (Fin.ext (by have := i.isLt; omega))
    rw [hy, LinearMap.map_smul, h, smul_zero]
  simpa using congrFun hw ⟨0, by omega⟩

/-- For `dim W = 1`, `r = 0`: `V` is a plane with orthogonal basis `(1, 0)`, `(0, z₀)`. -/
theorem aniso2_plane (hm : L.m = 1) (hr : L.r = 0) :
    finrank F L.V = 2 ∧ bform L.QV ((fun _ => 1, 0) : L.V) (0, L.z 0) = 0 ∧
      bform L.QV ((fun _ => 1, 0) : L.V) (fun _ => 1, 0) ≠ 0 ∧
      bform L.QV ((0, L.z 0) : L.V) (0, L.z 0) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hm, hr]
  · simp [LuoDatum.QV]
  · simpa [LuoDatum.QV] using aniso2_bformW hm
  · simpa [LuoDatum.QV, QuadraticMap.associated_eq_self_apply] using L.aniso

/-- For `dim V = 2`, `SO(V)` commutes with `so(V)`. -/
theorem aniso2_SOV_comm (hm : L.m = 1) (hr : L.r = 0) (g : ↥L.SOV) {X : L.EndV}
    (hX : X ∈ L.soV) : ((g : L.EndVˣ) : L.EndV) * X = X * ((g : L.EndVˣ) : L.EndV) := by
  obtain ⟨hd, h12, h1, h2⟩ := aniso2_plane hm hr
  obtain ⟨hQ, hdet⟩ := g.property
  exact Plane.plane_isometry_commute hd h12 h1 h2 hX hQ hdet

/-- For `dim V = 2`, `g⁻¹ X g = X` for `g ∈ SO(V)`, `X ∈ so(V)`. -/
theorem aniso2_conj (hm : L.m = 1) (hr : L.r = 0) (g : ↥L.SOV) {X : L.EndV} (hX : X ∈ L.soV) :
    (((g⁻¹ : ↥L.SOV) : L.EndVˣ) : L.EndV) * X * ((g : L.EndVˣ) : L.EndV) = X := by
  rw [mul_assoc, ← aniso2_SOV_comm hm hr g hX, InvMemClass.coe_inv, Units.inv_mul_cancel_left]

/-- For `dim V = 2`, `so(V)` is commutative. -/
theorem aniso2_comm (hm : L.m = 1) (hr : L.r = 0) {X Y : L.EndV} (hX : X ∈ L.soV)
    (hY : Y ∈ L.soV) : X * Y = Y * X := by
  obtain ⟨hd, h12, h1, h2⟩ := aniso2_plane hm hr
  exact Plane.plane_skew_commute hd h12 h1 h2 hX hY

/-- For `dim V = 2`, every `X ∈ so(V)` is semisimple (`X² = c`, `c ≠ 0` unless `X = 0`). -/
theorem aniso2_isSS (hm : L.m = 1) (hr : L.r = 0) {X : L.EndV} (hX : X ∈ L.soV) : IsSS F X := by
  obtain ⟨hd, h12, h1, h2⟩ := aniso2_plane hm hr
  obtain ⟨c, hc, hc0⟩ := Plane.plane_skew_sq hd h12 h1 h2 hX
  by_cases h0 : c = 0
  · rw [show X = 0 from hc0 h0]; exact isSS_zero F
  · have hc' : X * X = c • (1 : L.EndV) := hc
    refine isSS_of_aeval_eq_zero (p := Polynomial.X ^ 2 - Polynomial.C c)
      (Polynomial.separable_X_pow_sub_C c (by norm_num) h0).squarefree ?_
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [sq, hc', Algebra.algebraMap_eq_smul_one, sub_self]

/-- For `dim V = 2`, `so(V)_X = so(V)`. -/
theorem aniso2_lieCentralizer (hm : L.m = 1) (hr : L.r = 0) {X : L.EndV} (hX : X ∈ L.soV) :
    lieCentralizer L.soV X = L.soV := by
  ext Y
  rw [mem_lieCentralizer]
  exact ⟨fun h => h.1, fun h => ⟨h, aniso2_comm hm hr hX h⟩⟩

/-- For `dim V = 2`, every element of `so(V)_X = so(V)` is regular semisimple there. -/
theorem aniso2_isRegularSS (hm : L.m = 1) (hr : L.r = 0) {X Z : L.EndV} (hX : X ∈ L.soV)
    (hZ : Z ∈ lieCentralizer L.soV X) : IsRegularSS (lieCentralizer L.soV X) Z := by
  rw [aniso2_lieCentralizer hm hr hX] at hZ ⊢
  refine ⟨aniso2_isSS hm hr hZ, isLieAbelian_iff_forall_commute.mpr fun X₁ h₁ X₂ h₂ => ?_⟩
  exact aniso2_comm hm hr (mem_lieCentralizer.1 h₁).1 (mem_lieCentralizer.1 h₂).1

/-- W1's form `½ trace(XY)` is nondegenerate on `so(V)` for `V` nondegenerate. -/
theorem aniso2_restrictForm_nondeg (hV : IsNondeg L.QV) :
    (restrictForm L.soV L.bV).Nondegenerate := by
  have hsymm : ∀ X Y : ↥L.soV, restrictForm L.soV L.bV X Y = restrictForm L.soV L.bV Y X := by
    intro X Y
    change ⅟(2 : F) • LinearMap.trace F L.V (L.asV (X : L.EndV) * L.asV (Y : L.EndV)) =
      ⅟(2 : F) • LinearMap.trace F L.V (L.asV (Y : L.EndV) * L.asV (X : L.EndV))
    rw [LinearMap.trace_mul_comm]
  have hL : ∀ X : ↥L.soV, (∀ Y : ↥L.soV, restrictForm L.soV L.bV X Y = 0) → X = 0 := by
    intro X hX
    by_contra hne
    obtain ⟨Y, hY, hYt⟩ := LinearMap.BilinForm.exists_mem_skewAdjoint_trace_mul_ne_zero
      ⟨QuadraticMap.associated_isSymm F L.QV⟩ hV.1 X.property (fun h => hne (Subtype.ext h))
    have h := hX ⟨Y, hY⟩
    change ⅟(2 : F) • LinearMap.trace F L.V (L.asV (X : L.EndV) * Y) = 0 at h
    rw [smul_eq_mul] at h
    exact hYt ((mul_eq_zero.mp h).resolve_left (Invertible.ne_zero _))
  exact (LinearMap.IsSymm.isRefl ⟨hsymm⟩).nondegenerate_iff_separatingLeft.mpr hL

/-- The hypothesis `hsdV` of `exists_thetaF_conclusion_aniso2` holds for `V` nondegenerate
(from the literature axiom `exists_isSelfDual`). -/
theorem aniso2_exists_isSelfDual (hV : IsNondeg L.QV) :
    ∃ μ, IsSelfDual μ (restrictForm L.soV L.bV) ψ := by
  have := t2Space_of_moduleTopology F L.EndV
  have := IsModuleTopology.toContinuousSMul F L.EndV
  exact exists_isSelfDual_of_isInducing L.soV.incl.toLinearMap IsInducing.subtypeVal
    Subtype.val_injective _ (aniso2_restrictForm_nondeg hV) ψ

/-- **(V) The conclusion of `waldspurger2010_lemme_6_1_exists_thetaF` for `dim V = 2`, without
the axiom** (`dim W = 1`, `r = 0`), for every measure `μG` and test function `f`: `τ = μ_G(G) f`
satisfies `IsThetaFW1`.  Here `g⁻¹Xg = X` (`aniso2_conj`), so the pairing is `μ_G(G) ∫ f f'`; the
expansion at `X` is `c = τ(X)` on the zero orbit (`f` is locally constant and `ĵ(0, ·) = 1`, every
element of `so(V)` being regular semisimple).  The existence of a self-dual measure on `so(V)` is a
hypothesis (`aniso2_exists_isSelfDual` derives it from a literature axiom), so that no axiom is
used.  The statement covers the anisotropic plane, the case of the axiom with `so(V) ≠ 0` and
`dim V = 2`; it does not need `¬ IsHypPlane L.QV` (for a hyperbolic plane and Haar `μG`,
`μ_G(G)` is infinite, `μG.real Set.univ = 0`, and the witness is `0`). -/
theorem exists_thetaF_conclusion_aniso2 (hm : L.m = 1) (hr : L.r = 0)
    (hsdV : ∃ μ, IsSelfDual μ (restrictForm L.soV L.bV) ψ)
    (μG : Measure ↥L.SOV) (f : ↥L.soV → ℂ) (hf : IsTestFn f) :
    L.IsThetaFW1 ψ μG f (fun X => (μG.real Set.univ : ℂ) * f X) := by
  set τ : ↥L.soV → ℂ := fun X => (μG.real Set.univ : ℂ) * f X with hτ
  have hcont : Continuous τ := continuous_const.mul hf.1.continuous
  refine ⟨⟨fun g hg Y Z _ hZ => ?_, fun X _ => ?_⟩, ?_, hcont.continuousOn, fun f' _ => ?_⟩
  · -- invariance: `g Y g⁻¹ = Y`
    have hc : (g : L.EndV) * Y = Y * g := aniso2_SOV_comm hm hr ⟨g, hg⟩ Y.property
    have hZY : Z = Y := Subtype.ext (by rw [hZ, hc, mul_assoc, Units.mul_inv, mul_one])
    rw [hZY]
  · -- the expansion at `X`: `τ` is constant near `X`, and `ĵ(0, ·) = 1`
    classical
    obtain ⟨t, ht, hte⟩ := isOpen_induced_iff.1 (hf.1.isOpen_fiber (f X))
    have hXt : (X : L.EndV) ∈ t := by
      have : X ∈ Subtype.val ⁻¹' t := by rw [hte]; rfl
      exact this
    refine ⟨fun O => if O = zeroOrbit _ _ then τ X else 0,
      (Set.finite_singleton (zeroOrbit _ _)).subset fun O hO => by
        by_contra h; exact hO (by simp [Set.mem_singleton_iff.not.1 h]),
      (fun Y => (X : L.EndV) + Y) ⁻¹' t, ?_, fun Y hY hYc hYr Z hZ => ?_⟩
    · exact (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using ht.mem_nhds hXt)
    · have hsd : ∃ μ, IsSelfDual μ (restrictForm (lieCentralizer L.soV (X : L.EndV)) L.bV) ψ := by
        rw [aniso2_lieCentralizer hm hr X.property]; exact hsdV
      rw [finsum_eq_single _ (zeroOrbit _ _) (fun O hO => by simp [hO])]
      beta_reduce
      rw [ite_eq_left rfl, jHat_zeroOrbit_eq_one _ _ _ ψ hsd
        (fun W => aniso2_isRegularSS hm hr X.property W.property) hYc, mul_one]
      have hZt : Z ∈ Subtype.val ⁻¹' t := by
        change (Z : L.EndV) ∈ t
        rw [hZ]; exact hY
      rw [hte] at hZt
      simp only [hτ]
      rw [show f Z = f X from hZt]
  · -- local integrability
    have : (selfDualHaar L.soV L.bV ψ).IsAddHaarMeasure := selfDualMeasure_isAddHaar hsdV
    exact (hcont.integrable_of_hasCompactSupport (hf.2.mul_left)).locallyIntegrable
  · -- the pairing
    have hext : ∀ X : ↥L.soV, L.extV f (X : L.EndV) = f X := fun X => by
      simp [LuoDatum.extV, X.property]
    have hin : ∀ g : ↥L.SOV, (∫ X : ↥L.soV, L.extV f ((((g⁻¹ : ↥L.SOV) : L.EndVˣ) : L.EndV) *
        (X : L.EndV) * (((g : ↥L.SOV) : L.EndVˣ) : L.EndV)) * f' X ∂selfDualHaar L.soV L.bV ψ) =
        ∫ X : ↥L.soV, f X * f' X ∂selfDualHaar L.soV L.bV ψ := fun g => by
      congr 1; funext X; rw [aniso2_conj hm hr g X.property, hext]
    rw [integral_congr_ae (Eventually.of_forall hin), integral_const, Complex.real_smul]
    simp only [hτ, mul_assoc]
    exact integral_const_mul _ _

end Aniso2

end GSpinGGP.AxiomRedTeam
