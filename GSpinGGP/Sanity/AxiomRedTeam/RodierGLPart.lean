/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.RodierGLPart
import GSpinGGP.TraceFormula.LeviProductGerm
import GSpinGGP.TraceFormula.LuoTransfer
import GSpinGGP.Foundations.UnitarySchur
import GSpinGGP.Sanity.AxiomRedTeam.InducedCharacter
import GSpinGGP.Sanity.TxHarmonicAudit

/-!
# Red-team checks: germs at `1` for tempered representations of `L.glPart`

Checks of `rodier_germ_one_glPart` (`Literature/RodierGLPart.lean`).  Every `(V)` check below is
proved without `rodier_germ_one_glPart`.

* **(V) Abelian `L.glPart` / `L.glLie`** (`check_rodier_glPart_of_comm`): whenever `L.glPart` and
  `L.glLie` are abelian, every element is semisimple, and `0` is the sole nilpotent element of
  `L.glLie`, Schur's lemma (`dixmier_commutant_scalar`) makes every irreducible unitary
  representation `ρ` a 1-dimensional continuous unitary character `χ`, forces `θ = χ` everywhere
  (hence `θ 1 = 1`), and evaluating any local expansion `c` at `X = 0` yields `c O = 1` for every
  `O`.
* **(V) Empty flags (`L.glPart = F^× × F^×`, non-compact centre)** (`check_empty_flags`): for
  every datum `d` and empty-flag Levi `L`, `(restrictForm L.glLie d.bilin).Nondegenerate` holds
  (`empty_flags_hnd`) and every `(ρ, θ, c, O)` satisfies `c O = 1` without the axiom.
* **(V) Residue characteristic `2` (`toyD` over `ℚ_[2]`)** (`check_toyD_q2`): all hypotheses of
  `rodier_germ_one_glPart` (including `IsTempered` for `trivialRep` and `O ∈ NilReg`) hold over
  `ℚ_[2]` with non-compact centre `ℚ_[2]^× × ℚ_[2]^×`, and `c O = 1` holds without the axiom.
* **(V) Torus Levi (`gl2Data` / `gl2Levi`)** (`check_gl2Levi`): `L.glPart = L.Mamb` and
  `L.glLie = L.lie` are abelian, `hnd` holds (`gl2Levi_hnd`), all continuous unitary characters
  are tempered, and `c O = 1` holds for every `(ρ, θ, c, O)` without the axiom.
* **(V) `hnd` satisfiable whenever there is a Levi map** (`hnd_glPart`): proved unconditionally
  from `IsLeviMap.isIdealSum_levi`, `IsIdealSum.restrictForm_nondegenerate_left`, and
  `IsLeviMap.restrictForm_glLie_nondegenerate`.
* **(V) Uniqueness on `C`** (`germ_unique_glPart`): two expansions `c₁, c₂` of `θC` at `1` agree
  on `NilReg` via `hasGermExpansion_levi_prod` at a regular `g₀` and `germ_unique_levi` (without
  `rodier_germ_one_glPart`), so the universal quantifier over expansions `c` asserts nothing beyond
  `germ_unique_levi`.
* **(V) Sharpness of `IsTempered` on a `GL₂`-step** (`check_gl2_step_trivial_germ_zero`,
  `check_gl2_step_not_isTempered`): on `split4Data` (`W = F⁴` with `q(v) = v₀v₁ + v₂v₃`) with
  the 2-dimensional isotropic flag `span {e₀, e₂}` on `W` and the empty flag on `V`, `L.glLie` has
  a `𝔤𝔩₂` factor with nondegenerate trace form (`split4GL2_hnd`) and a nonzero regular nilpotent
  orbit `O_reg ≠ 0`; the trivial representation of `L.glPart` is irreducible unitary with
  continuous character `1` and local expansion `Pi.single (zeroOrbit _ _) 1` at `1`, whose
  coefficient at `O_reg` is `0 ≠ 1`.  Hence `rodier_germ_one_glPart` forces
  `¬ IsTempered (trivialRep ↥L.glPart)` and `IsTempered` cannot be weakened to `ρ.IsIrreducible`.
* **Live automation probes** (`automation_probe_rodier_toyD`, `automation_probe_rodier_gl2Levi`):
  `rodier_germ_one_glPart` instantiated at `toyD` and `gl2Levi`; `grind` and `simp_all` do not
  derive `False`.

Not covered in Lean: a genuine tempered infinite-dimensional representation on a nonabelian
`GL_n`-step (`n ≥ 2`).
-/

noncomputable section

open MeasureTheory Topology Filter Module CliffordAlgebra GSpinGGP GSpinGGP.Sanity
open GSpinGGP.AxiomRedTeam

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace GSpinGGP.AxiomRedTeam.RodierGLPartCheck

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 1. Shared (V) check for abelian `L.glPart` and `L.glLie` -/

section AbelianGLPart

/-- The kernel of a continuous homomorphism from a totally disconnected locally compact group
into `Circle` is open (no small subgroups in `Circle`). -/
private theorem isOpen_ker_circle {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (χ : G →* Circle) (hχ : Continuous χ) : IsOpen ((χ.ker : Subgroup G) : Set G) := by
  have hnb : {z : Circle | ‖(z : ℂ) - 1‖ < 1} ∈ 𝓝 (1 : Circle) :=
    (isOpen_lt ((continuous_subtypeVal.sub continuous_const).norm) continuous_const).mem_nhds
      (by show ‖((1 : Circle) : ℂ) - 1‖ < 1; simp)
  obtain ⟨U, hUo, -, hUsub⟩ := exists_compactOpenSubgroup_subset
    (χ ⁻¹' {z : Circle | ‖(z : ℂ) - 1‖ < 1})
    (hχ.continuousAt.preimage_mem_nhds (by simpa using hnb))
  have hUle : U ≤ χ.ker := fun u hu => by
    by_contra hne
    have harg : ∀ n : ℕ, ‖((χ (u ^ n) : ℂ)) - 1‖ < 1 := fun n => hUsub (U.pow_mem hu n)
    have h1 : (χ u : ℂ) ≠ 1 := fun h => hne (Subtype.ext h)
    set θ := Complex.arg (χ u : ℂ)
    have hθ0 : θ ≠ 0 := fun h => h1 (by
      have hnorm : ‖(χ u : ℂ)‖ = 1 := Circle.norm_coe _
      have hre : 0 ≤ (χ u : ℂ).re := (Complex.arg_eq_zero_iff.1 h).1
      have him : (χ u : ℂ).im = 0 := (Complex.arg_eq_zero_iff.1 h).2
      have hval : (χ u : ℂ) = ((χ u : ℂ).re : ℂ) := Complex.ext rfl (by simp [him])
      rw [hval, Complex.norm_of_nonneg hre] at hnorm
      rw [hval, hnorm, Complex.ofReal_one])
    have hθ_abs_pos : 0 < |θ| := abs_pos.2 hθ0
    have hθ_le : |θ| ≤ Real.pi := abs_le.2 ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    let n : ℕ := Nat.floor (Real.pi / |θ|)
    have hn_pos : 1 ≤ n := Nat.le_floor (by rw [Nat.cast_one, one_le_div hθ_abs_pos]; exact hθ_le)
    have hn_le : (n : ℝ) * |θ| ≤ Real.pi :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg Real.pi_pos.le hθ_abs_pos.le))
        hθ_abs_pos.le).trans (by rw [div_mul_cancel₀ _ hθ_abs_pos.ne'])
    have hn_gt : Real.pi / 2 < (n : ℝ) * |θ| := by
      by_cases hhalf : |θ| ≤ Real.pi / 2
      · have hlt := Nat.lt_floor_add_one (Real.pi / |θ|)
        have h1' : Real.pi < ((n : ℝ) + 1) * |θ| := by
          have := mul_lt_mul_of_pos_right hlt hθ_abs_pos
          rwa [div_mul_cancel₀ _ hθ_abs_pos.ne'] at this
        linarith
      · push Not at hhalf
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        nlinarith
    have hcos_neg : Real.cos ((n : ℝ) * θ) < 0 := by
      have habs : Real.cos ((n : ℝ) * θ) = Real.cos ((n : ℝ) * |θ|) := by
        rcases le_or_gt 0 θ with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, mul_neg, Real.cos_neg]
      rw [habs]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt hn_gt (lt_of_le_of_lt hn_le (by linarith [Real.pi_pos]))
    have hpow : (χ (u ^ n) : ℂ) = Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [map_pow, Circle.coe_pow]
      have hu_exp : (χ u : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) := by
        have := Complex.norm_mul_exp_arg_mul_I (χ u : ℂ)
        simpa [Circle.norm_coe, θ] using this.symm
      rw [hu_exp, ← Complex.exp_natCast_mul]
      congr 1; push_cast; ring
    have hnorm_ge : 1 ≤ ‖(χ (u ^ n) : ℂ) - 1‖ := by
      rw [hpow]
      have hre : (Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) - 1).re =
          Real.cos ((n : ℝ) * θ) - 1 := by
        rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
      have habs_re := Complex.abs_re_le_norm
        (Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) - 1)
      rw [hre] at habs_re
      have : 1 < |Real.cos ((n : ℝ) * θ) - 1| := by
        rw [abs_of_neg (by linarith)]; linarith
      linarith
    linarith [harg n]
  exact Subgroup.isOpen_mono hUle hUo

/-- **(V) Shared check for abelian `L.glPart` and `L.glLie` (axiom-free)**: if `C = L.glPart` and
`𝔠 = L.glLie` are abelian, every element of `C` and `𝔠` is semisimple, and `0` is the only
nilpotent element of `𝔠`, then for every irreducible unitary representation `ρ` of `C`, every
continuous character `θ` of `ρ`, every expansion `c` of `θ` at `1`, and every `O`, `c O = 1`. -/
theorem check_rodier_glPart_of_comm (d : GGPData F) (ψ : NontrivialAddChar F)
    (L : d.FlagLeviDatum) (hnd : (restrictForm L.glLie d.bilin).Nondegenerate)
    (hcomm_G : ∀ a b : ↥L.glPart, a * b = b * a)
    (hcomm_L : ∀ X ∈ L.glLie, ∀ Y ∈ L.glLie, X * Y = Y * X)
    (hss_G : ∀ g : ↥L.glPart, IsSS F ((g : d.ambientˣ) : d.ambient))
    (hss_L : ∀ X ∈ L.glLie, IsSS F X)
    (hnil_L : ∀ X ∈ L.glLie, IsNilpotent X → X = 0)
    (ρ : UnitaryRep ↥L.glPart) (hρ : ρ.IsIrreducible)
    (θ : ↥L.glPart → ℂ) (hθ : IsCharacterOf ρ θ)
    (hcont : ContinuousOn θ (regularSet L.glPart L.glLie))
    (c : NilOrbit (grpCentralizer L.glPart (1 : ↥L.glPart))
      (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)) → ℂ)
    (hc : HasGermExpansion L.glPart L.glLie d.bilin ψ θ 1 c)
    (O : NilOrbit (grpCentralizer L.glPart (1 : ↥L.glPart))
      (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient))) :
    c O = 1 := by
  haveI := subgroup_t2Space F d.ambient L.glPart
  haveI := totallyDisconnectedSpace_subgroup F d.ambient L.glPart
  haveI := subgroup_sigmaCompactSpace_of_isClosed F d.ambient L.glPart L.isClosed_glPart
  -- Step 1: By Schur's lemma, `ρ` is a 1-dimensional continuous unitary character `χ`.
  have hscal : ∀ g : ↥L.glPart, ∃ lam : ℂ, ρ.ρ g = lam • (1 : ρ.H →L[ℂ] ρ.H) := fun g =>
    dixmier_commutant_scalar ρ hρ (ρ.ρ g) fun h => by rw [← map_mul, ← map_mul, hcomm_G]
  choose lam hlam using hscal
  haveI : Nontrivial ρ.H := hρ.1
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : ρ.H)
  have hlam_norm : ∀ g, ‖lam g‖ = 1 := fun g => by
    have hu : ‖ρ.ρ g v₀‖ = ‖v₀‖ := ρ.isUnitary.norm_map g v₀
    rw [hlam g] at hu
    change ‖lam g • v₀‖ = ‖v₀‖ at hu
    rw [norm_smul] at hu
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 hv₀) (by simpa using hu)
  have hlam_one : lam 1 = 1 := by
    have h1 : ρ.ρ 1 v₀ = v₀ := by simp
    rw [hlam 1] at h1
    change lam 1 • v₀ = v₀ at h1
    exact (smul_left_injective ℂ hv₀) (by simpa using h1)
  have hlam_mul : ∀ g₁ g₂, lam (g₁ * g₂) = lam g₁ * lam g₂ := fun g₁ g₂ => by
    have h := congrArg (fun T : ρ.H →L[ℂ] ρ.H => T v₀) (map_mul ρ.ρ g₁ g₂)
    change ρ.ρ (g₁ * g₂) v₀ = ρ.ρ g₁ (ρ.ρ g₂ v₀) at h
    rw [hlam, hlam, hlam] at h
    change lam (g₁ * g₂) • v₀ = lam g₁ • (lam g₂ • v₀) at h
    rw [smul_smul] at h
    exact (smul_left_injective ℂ hv₀) h
  let χ : ↥L.glPart →* Circle :=
    { toFun := fun g => ⟨lam g, by simp [Submonoid.unitSphere, hlam_norm g]⟩
      map_one' := Subtype.ext hlam_one
      map_mul' := fun g₁ g₂ => Subtype.ext (hlam_mul g₁ g₂) }
  have hχ_cont : Continuous χ := by
    refine Continuous.subtype_mk ?_ _
    have hinner : lam = fun g : ↥L.glPart => inner ℂ v₀ (ρ.ρ g v₀) / inner ℂ v₀ v₀ := funext fun g => by
      rw [hlam g]
      change lam g = inner ℂ v₀ (lam g • v₀) / inner ℂ v₀ v₀
      rw [inner_smul_right, mul_div_cancel_right₀ _ (inner_self_ne_zero.2 hv₀)]
    rw [hinner]
    exact (continuous_const.inner (ρ.strongCont v₀)).div_const _
  -- Step 2: `dim ρ.H = 1` (the line `ℂ • v₀` is closed and `ρ`-invariant, hence `⊤`).
  have hspan_top : Submodule.span ℂ ({v₀} : Set ρ.H) = ⊤ := by
    have hfd : FiniteDimensional ℂ (Submodule.span ℂ ({v₀} : Set ρ.H)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton v₀)
    have hcl : IsClosed (Submodule.span ℂ ({v₀} : Set ρ.H) : Set ρ.H) :=
      Submodule.isClosed_of_finiteDimensional _
    have hinv : ∀ g, ∀ v ∈ Submodule.span ℂ ({v₀} : Set ρ.H),
        ρ.ρ g v ∈ Submodule.span ℂ ({v₀} : Set ρ.H) := fun g v hv => by
      rw [hlam g]
      change lam g • v ∈ _
      exact Submodule.smul_mem _ _ hv
    have hne : Submodule.span ℂ ({v₀} : Set ρ.H) ≠ ⊥ := fun h =>
      hv₀ ((Submodule.mem_bot ℂ).1 (h ▸ Submodule.subset_span (Set.mem_singleton v₀)))
    exact (hρ.2 _ hcl hinv).resolve_left hne
  have hfinrank : Module.finrank ℂ ρ.H = 1 := by
    rw [← finrank_top, ← hspan_top, finrank_span_singleton hv₀]
  haveI : FiniteDimensional ℂ ρ.H := Module.finite_of_finrank_pos (by omega)
  -- Step 3: `χ` is a character of `ρ`, hence `θ = χ` everywhere (`C_reg = univ`).
  have hchar_χ : IsCharacterOf ρ (fun g => (χ g : ℂ)) := by
    refine ⟨(continuous_subtypeVal.comp hχ_cont).locallyIntegrable, fun f hf => ?_⟩
    obtain ⟨K, hKo, hKc, hKb⟩ := exists_biInvariant exists_compactOpenSubgroup_subset hf
    have hker_o := isOpen_ker_circle χ hχ_cont
    let K' : Subgroup ↥L.glPart := K ⊓ χ.ker
    have hK'o : IsOpen (K' : Set ↥L.glPart) := hKo.inter hker_o
    have hK'c : IsCompact (K' : Set ↥L.glPart) :=
      hKc.of_isClosed_subset (Subgroup.isClosed_of_isOpen K' hK'o) Set.inter_subset_left
    have hK'b : ∀ k ∈ K', ∀ g, f (k * g) = f g ∧ f (g * k) = f g := fun k hk g => hKb k hk.1 g
    have hfix : fixedSpace ρ K' = ⊤ := eq_top_iff.2 fun v _ k hk => by
      rw [hlam k]
      change lam k • v = v
      have hk1 : lam k = 1 := congrArg Subtype.val hk.2
      rw [hk1, one_smul]
    have hTD : TraceDatum ρ f K' :=
      ⟨hK'o, hK'c, hK'b, inferInstance, fun v hv => opOf_mem_fixedSpace _ hf hK'b hv⟩
    rw [traceOf_eq _ _ K' hTD]
    have hop : ∀ v : ρ.H, opOf ρ f v =
        (∫ g, (χ g : ℂ) * f g ∂(Measure.haar : Measure ↥L.glPart)) • v := fun v => by
      rw [opOf_apply _ (opIntegrable_of_mem_testFunctions _ hf)]
      have hfun : (fun g : ↥L.glPart => f g • ρ.ρ g v) =
          fun g => ((χ g : ℂ) * f g) • v := by
        funext g
        rw [hlam g]
        change f g • (lam g • v) = (lam g * f g) • v
        rw [smul_smul, mul_comm (f g) (lam g)]
      rw [hfun, integral_smul_const]
    have hres : (opOf ρ f).toLinearMap.restrict hTD.2.2.2.2 =
        (∫ g, (χ g : ℂ) * f g ∂(Measure.haar : Measure ↥L.glPart)) • LinearMap.id := by
      ext v
      simp only [LinearMap.coe_restrict_apply, ContinuousLinearMap.coe_coe, LinearMap.smul_apply,
        LinearMap.id_coe, id_eq, Submodule.coe_smul]
      exact hop v
    rw [hres, map_smul, LinearMap.trace_id, hfix, finrank_top, hfinrank]
    simp
  have hCreg_univ : regularSet L.glPart L.glLie = Set.univ := Set.eq_univ_of_forall fun g =>
    ⟨hss_G g, isLieAbelian_iff_forall_commute.2 fun X hX Y hY =>
      hcomm_L X (mem_lieCentralizer.1 hX).1 Y (mem_lieCentralizer.1 hY).1⟩
  rw [hCreg_univ, continuousOn_univ] at hcont
  have hθ_eq : θ = fun g => (χ g : ℂ) :=
    (Continuous.ae_eq_iff_eq _ hcont (continuous_subtypeVal.comp hχ_cont)).1
      (hθ.ae_eq hchar_χ)
  have hθ1 : θ 1 = 1 := by rw [hθ_eq]; exact hlam_one
  -- Step 4: Evaluate the local expansion `hc` at `X = 0`, `y = 1`.
  have hlie1 : lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient) = L.glLie :=
    lieCentralizer_one L.glLie
  have hreg_all : ∀ X : ↥(lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)),
      IsRegularSS (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient))
        (X : d.ambient) := fun X =>
    ⟨hss_L X.1 (mem_lieCentralizer.1 X.2).1,
      isLieAbelian_iff_forall_commute.2 fun a ha b hb =>
        hcomm_L a (mem_lieCentralizer.1 (mem_lieCentralizer.1 ha).1).1
          b (mem_lieCentralizer.1 (mem_lieCentralizer.1 hb).1).1⟩
  have hsub : Subsingleton (NilOrbit (grpCentralizer L.glPart (1 : ↥L.glPart))
      (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient))) := ⟨fun a b => by
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    have ha0 : a.1 = 0 := hnil_L a.1 (mem_lieCentralizer.1 a.2.1).1 a.2.2
    have hb0 : b.1 = 0 := hnil_L b.1 (mem_lieCentralizer.1 b.2.1).1 b.2.2
    exact Quotient.sound ⟨1, Subgroup.one_mem _, by simp [ha0, hb0]⟩⟩
  have hnd1 : (restrictForm (lieCentralizer L.glLie
      (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)) d.bilin).Nondegenerate := by
    rw [hlie1]; exact hnd
  have hsd : ∃ μ, IsSelfDual μ (restrictForm
      (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)) d.bilin) ψ :=
    ⟨_, isSelfDual_selfDualHaar_of_nondegenerate _ hnd1 ψ⟩
  obtain ⟨-, ω, hω, hexp⟩ := hc
  have h0 := hexp 0 (mem_of_mem_nhds hω) (zero_mem _) (hreg_all 0) 1
    (by rw [expA_zero_eq_one, mul_one])
  rw [hθ1, finsum_eq_single _ (zeroOrbit _ _) (fun O' hO' => (hO' (Subsingleton.elim _ _)).elim),
    jHat_zeroOrbit_eq_one _ _ _ ψ hsd hreg_all (zero_mem _), mul_one,
    ← Subsingleton.elim O (zeroOrbit _ _)] at h0
  exact h0.symm

end AbelianGLPart

/-! ## 2. (V) Empty flags (`L.glPart = F^× × F^×`) and `toyD` over `ℚ_[2]` -/

section EmptyFlags

/-- For empty flags, every element of `L.glLie` is a pair of scalars `(r, s) ∈ F × F`. -/
theorem empty_flags_mem_glLie_iff (d : GGPData F) (L : d.FlagLeviDatum)
    (hW : L.FW.len = 0) (hV : L.FV.len = 0) {X : d.ambient} :
    X ∈ L.glLie ↔ ∃ r s : F, X = (algebraMap F _ r, algebraMap F _ s) := by
  have hwtW0 : wtSpan L.bW L.wtW 0 = ⊤ := by
    rw [wtSpan, show {i | L.wtW i = 0} = Set.univ from
      Set.eq_univ_of_forall (FlagLeviDatumCheck.wtW_eq_zero L hW), Set.image_univ, Basis.span_eq]
  have hwtV0 : wtSpan L.bV L.wtV 0 = ⊤ := by
    rw [wtSpan, show {i | L.wtV i = 0} = Set.univ from
      Set.eq_univ_of_forall (FlagLeviDatumCheck.wtV_eq_zero L hV), Set.image_univ, Basis.span_eq]
  constructor
  · intro hX
    obtain ⟨hXl, hXc⟩ := L.mem_glLie.1 hX
    obtain ⟨hcW, hcV⟩ := L.forall_wtZeroVec_iff.1 hXc
    have hXlie : X ∈ d.lie := L.lie_le hXl
    have hadW : adV d.QW X.1 = 0 := LinearMap.ext fun w =>
      ι_injective d.QW (by
        rw [LinearMap.zero_apply, map_zero, ι_adV hXlie.1]
        exact sub_eq_zero.2 (hcW w (hwtW0 ▸ trivial)).eq)
    have hadV : adV d.QV X.2 = 0 := LinearMap.ext fun v =>
      ι_injective d.QV (by
        rw [LinearMap.zero_apply, map_zero, ι_adV hXlie.2]
        exact sub_eq_zero.2 (hcV v (hwtV0 ▸ trivial)).eq)
    obtain ⟨r, hr⟩ := eq_algebraMap_of_adV_eq_zero d.nondeg hXlie.1 hadW
    obtain ⟨s, hs⟩ := eq_algebraMap_of_adV_eq_zero d.nondeg_QV hXlie.2 hadV
    exact ⟨r, s, Prod.ext hr hs⟩
  · rintro ⟨r, s, rfl⟩
    exact L.scalar_mem_glLie r s

/-- For empty flags, every element of `L.glPart` is a pair of nonzero scalars `(a, b) ∈ F^× × F^×`. -/
theorem empty_flags_mem_glPart_iff (d : GGPData F) (L : d.FlagLeviDatum)
    (hW : L.FW.len = 0) (hV : L.FV.len = 0) {c : d.ambientˣ} :
    c ∈ L.glPart ↔ ∃ a b : Fˣ, (c : d.ambient) = (algebraMap F _ (a : F), algebraMap F _ (b : F)) := by
  have hwtW0 : wtSpan L.bW L.wtW 0 = ⊤ := by
    rw [wtSpan, show {i | L.wtW i = 0} = Set.univ from
      Set.eq_univ_of_forall (FlagLeviDatumCheck.wtW_eq_zero L hW), Set.image_univ, Basis.span_eq]
  have hwtV0 : wtSpan L.bV L.wtV 0 = ⊤ := by
    rw [wtSpan, show {i | L.wtV i = 0} = Set.univ from
      Set.eq_univ_of_forall (FlagLeviDatumCheck.wtV_eq_zero L hV), Set.image_univ, Basis.span_eq]
  constructor
  · intro hc
    obtain ⟨hcM, hcw⟩ := L.mem_glPart.1 hc
    obtain ⟨hcW, hcV⟩ := L.forall_wtZeroVec_iff.1 hcw
    obtain ⟨g, -, hg⟩ := hcM
    have hspecW : specP d.QW (d.fst g) = 1 := LinearEquiv.ext fun w => ι_injective d.QW (by
      rw [ι_specP]
      have h1 : ((g : d.ambientˣ) : d.ambient).1 =
          ((d.fst g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := rfl
      have hcomm : Commute ((d.fst g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
          (ι d.QW w) := by
        have := hcW w (hwtW0 ▸ trivial)
        rwa [← hg] at this
      rw [hcomm.eq, mul_assoc, Units.mul_inv, mul_one]; rfl)
    have hspecV : specP d.QV (d.snd g) = 1 := LinearEquiv.ext fun v => ι_injective d.QV (by
      rw [ι_specP]
      have hcomm : Commute ((d.snd g : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)
          (ι d.QV v) := by
        have := hcV v (hwtV0 ▸ trivial)
        rwa [← hg] at this
      rw [hcomm.eq, mul_assoc, Units.mul_inv, mul_one]; rfl)
    obtain ⟨a, ha⟩ : d.fst g ∈ (scalarGSpin d.QW).range := by
      rw [← ker_specP d.nondeg]; exact hspecW
    obtain ⟨b, hb⟩ : d.snd g ∈ (scalarGSpin d.QV).range := by
      rw [← ker_specP d.nondeg_QV]; exact hspecV
    refine ⟨a, b, ?_⟩
    rw [← hg]
    refine Prod.ext ?_ ?_
    · change ((d.fst g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = _
      rw [← ha]; rfl
    · change ((d.snd g : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) = _
      rw [← hb]; rfl
  · rintro ⟨a, b, hab⟩
    have hM : L.Mamb = d.G := FlagLeviDatumCheck.Mamb_eq_of_len_eq_zero L hW hV
    have hcG : c ∈ d.G := by
      have hp : ((d.pair (scalarGSpin d.QW a, scalarGSpin d.QV b) : ↥d.G) : d.ambientˣ) = c :=
        Units.ext hab.symm
      rw [← hp]
      exact (d.pair (scalarGSpin d.QW a, scalarGSpin d.QV b)).2
    refine L.mem_glPart.2 ⟨hM.symm ▸ hcG, fun z _ => ?_⟩
    rw [hab]
    exact (d.commute_scalar (a : F) (b : F) z).eq.symm

/-- **(V) For empty flags, `(restrictForm L.glLie d.bilin).Nondegenerate` holds** (axiom-free). -/
theorem empty_flags_hnd (d : GGPData F) (L : d.FlagLeviDatum)
    (hW : L.FW.len = 0) (hV : L.FV.len = 0) :
    (restrictForm L.glLie d.bilin).Nondegenerate := by
  have key : ∀ X ∈ L.glLie, (∀ Y ∈ L.glLie, d.bilin X Y = 0) → X = 0 := by
    intro X hX h
    obtain ⟨r, s, rfl⟩ := (empty_flags_mem_glLie_iff d L hW hV).1 hX
    have h10 := h _ (L.scalar_mem_glLie 1 0)
    have h01 := h _ (L.scalar_mem_glLie 0 1)
    rw [GGPData.bilin_eq_scalarTrace] at h10 h01
    simp only [Prod.fst_mul, Prod.snd_mul, map_one, map_zero, mul_one, mul_zero,
      scalarTrace_algebraMap, map_zero, mul_zero, add_zero, zero_add] at h10 h01
    have hr : r = 0 := (mul_eq_zero.1 h10).resolve_left (pow_ne_zero _ two_ne_zero)
    have hs : s = 0 := (mul_eq_zero.1 h01).resolve_left (pow_ne_zero _ two_ne_zero)
    rw [hr, hs, map_zero, map_zero]; rfl
  refine ⟨fun X h => Subtype.ext (key X.1 X.2 fun Y hY => h ⟨Y, hY⟩),
    fun X h => Subtype.ext (key X.1 X.2 fun Y hY => ?_)⟩
  rw [ggp_bilin_symm]; exact h ⟨Y, hY⟩

/-- **(V) Axiom 4 at empty flags (any datum `d`, axiom-free)**: `c O = 1` for every irreducible
unitary `ρ`, continuous character `θ`, expansion `c`, and orbit `O`. -/
theorem check_empty_flags (d : GGPData F) (ψ : NontrivialAddChar F) (L : d.FlagLeviDatum)
    (hW : L.FW.len = 0) (hV : L.FV.len = 0)
    (ρ : UnitaryRep ↥L.glPart) (hρ : ρ.IsIrreducible)
    (θ : ↥L.glPart → ℂ) (hθ : IsCharacterOf ρ θ)
    (hcont : ContinuousOn θ (regularSet L.glPart L.glLie))
    (c : NilOrbit (grpCentralizer L.glPart (1 : ↥L.glPart))
      (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)) → ℂ)
    (hc : HasGermExpansion L.glPart L.glLie d.bilin ψ θ 1 c)
    (O : NilOrbit (grpCentralizer L.glPart (1 : ↥L.glPart))
      (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient))) :
    c O = 1 := by
  refine check_rodier_glPart_of_comm d ψ L (empty_flags_hnd d L hW hV)
    (fun g₁ g₂ => ?_) (fun X hX Y hY => ?_) (fun g => ?_) (fun X hX => ?_) (fun X hX hn => ?_)
    ρ hρ θ hθ hcont c hc O
  · obtain ⟨a₁, b₁, h₁⟩ := (empty_flags_mem_glPart_iff d L hW hV).1 g₁.2
    obtain ⟨a₂, b₂, h₂⟩ := (empty_flags_mem_glPart_iff d L hW hV).1 g₂.2
    refine Subtype.ext (Units.ext ?_)
    change ((g₁ : d.ambientˣ) : d.ambient) * ((g₂ : d.ambientˣ) : d.ambient) =
      ((g₂ : d.ambientˣ) : d.ambient) * ((g₁ : d.ambientˣ) : d.ambient)
    rw [h₁, h₂, Prod.mk_mul_mk, Prod.mk_mul_mk, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      mul_comm (a₁ : F), mul_comm (b₁ : F)]
  · obtain ⟨r₁, s₁, rfl⟩ := (empty_flags_mem_glLie_iff d L hW hV).1 hX
    obtain ⟨r₂, s₂, rfl⟩ := (empty_flags_mem_glLie_iff d L hW hV).1 hY
    exact (d.commute_scalar r₁ s₁ _).eq
  · obtain ⟨a, b, hab⟩ := (empty_flags_mem_glPart_iff d L hW hV).1 g.2
    rw [hab]; exact isSS_prod (isSS_algebraMap (a : F)) (isSS_algebraMap (b : F))
  · obtain ⟨r, s, rfl⟩ := (empty_flags_mem_glLie_iff d L hW hV).1 hX
    exact isSS_prod (isSS_algebraMap r) (isSS_algebraMap s)
  · obtain ⟨r, s, rfl⟩ := (empty_flags_mem_glLie_iff d L hW hV).1 hX
    have hr : IsNilpotent r := by
      obtain ⟨k, hk⟩ := hn.map (RingHom.fst _ _)
      refine ⟨k, ?_⟩
      have h1 : algebraMap F (CliffordAlgebra d.QW) (r ^ k) = 0 := by rw [map_pow]; exact hk
      exact (algebraMap F (CliffordAlgebra d.QW)).injective (by simpa using h1)
    have hs : IsNilpotent s := by
      obtain ⟨k, hk⟩ := hn.map (RingHom.snd _ _)
      refine ⟨k, ?_⟩
      have h1 : algebraMap F (CliffordAlgebra d.QV) (s ^ k) = 0 := by rw [map_pow]; exact hk
      exact (algebraMap F (CliffordAlgebra d.QV)).injective (by simpa using h1)
    rw [IsNilpotent.eq_zero hr, IsNilpotent.eq_zero hs, map_zero, map_zero]; rfl

open Classical in
/-- **(V) Residue characteristic `2` (`toyD` over `ℚ_[2]`, non-compact centre)**: every hypothesis
of `rodier_germ_one_glPart` is satisfied for `trivialRep` (including `IsTempered` and `O ∈ NilReg`)
and the conclusion `c O = 1` holds without the axiom. -/
theorem check_toyD_q2 (ψ : NontrivialAddChar ℚ_[2]) :
    let d := toyD (F := ℚ_[2])
    ∃ (L : d.FlagLeviDatum) (_ : (restrictForm L.glLie d.bilin).Nondegenerate)
      (ρ : UnitaryRep ↥L.glPart) (_ : IsTempered ρ)
      (θ : ↥L.glPart → ℂ) (_ : IsCharacterOf ρ θ)
      (_ : ContinuousOn θ (regularSet L.glPart L.glLie))
      (c : NilOrbit (grpCentralizer L.glPart (1 : ↥L.glPart))
        (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)) → ℂ)
      (_ : HasGermExpansion L.glPart L.glLie d.bilin ψ θ 1 c)
      (O : NilOrbit (grpCentralizer L.glPart (1 : ↥L.glPart))
        (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient))),
      O ∈ NilReg _ _ ∧ c O = 1 := by
  intro d
  obtain ⟨L, hW, hV⟩ := d.exists_flagLeviDatum (emptyFlag d.QW) (emptyFlag d.QV)
  have hW0 : L.FW.len = 0 := by rw [hW]; rfl
  have hV0 : L.FV.len = 0 := by rw [hV]; rfl
  have hnd := empty_flags_hnd d L hW0 hV0
  haveI := subgroup_t2Space ℚ_[2] d.ambient L.glPart
  haveI := totallyDisconnectedSpace_subgroup ℚ_[2] d.ambient L.glPart
  haveI := subgroup_sigmaCompactSpace_of_isClosed ℚ_[2] d.ambient L.glPart L.isClosed_glPart
  have hcomm_G : ∀ a b : ↥L.glPart, a * b = b * a := fun g₁ g₂ => by
    obtain ⟨a₁, b₁, h₁⟩ := (empty_flags_mem_glPart_iff d L hW0 hV0).1 g₁.2
    obtain ⟨a₂, b₂, h₂⟩ := (empty_flags_mem_glPart_iff d L hW0 hV0).1 g₂.2
    refine Subtype.ext (Units.ext ?_)
    change ((g₁ : d.ambientˣ) : d.ambient) * ((g₂ : d.ambientˣ) : d.ambient) =
      ((g₂ : d.ambientˣ) : d.ambient) * ((g₁ : d.ambientˣ) : d.ambient)
    rw [h₁, h₂, Prod.mk_mul_mk, Prod.mk_mul_mk, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      mul_comm (a₁ : ℚ_[2]), mul_comm (b₁ : ℚ_[2])]
  have htemp : IsTempered (trivialRep ↥L.glPart) :=
    ⟨trivialRep_isIrreducible _,
      weaklyContainedIn_leftRegular_of_isClosed_comm ℚ_[2] L.glPart L.isClosed_glPart hcomm_G _
        (trivialRep_ρ_apply _)⟩
  have hch : IsCharacterOf (trivialRep ↥L.glPart) (fun _ => 1) := isCharacterOf_trivialRep
  have hcont : ContinuousOn (fun _ : ↥L.glPart => (1 : ℂ)) (regularSet L.glPart L.glLie) :=
    continuousOn_const
  have hlie1 : lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient) = L.glLie :=
    lieCentralizer_one L.glLie
  have hnd1 : (restrictForm (lieCentralizer L.glLie
      (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)) d.bilin).Nondegenerate := by
    rw [hlie1]; exact hnd
  have hsd : ∃ μ, IsSelfDual μ (restrictForm
      (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)) d.bilin) ψ :=
    ⟨_, isSelfDual_selfDualHaar_of_nondegenerate _ hnd1 ψ⟩
  have hcomm_L : ∀ X ∈ L.glLie, ∀ Y ∈ L.glLie, X * Y = Y * X := fun X hX Y hY => by
    obtain ⟨r₁, s₁, rfl⟩ := (empty_flags_mem_glLie_iff d L hW0 hV0).1 hX
    obtain ⟨r₂, s₂, rfl⟩ := (empty_flags_mem_glLie_iff d L hW0 hV0).1 hY
    exact (d.commute_scalar r₁ s₁ _).eq
  have hreg_all : ∀ X : ↥(lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)),
      IsRegularSS (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient))
        (X : d.ambient) := fun X => by
    obtain ⟨r, s, hrs⟩ := (empty_flags_mem_glLie_iff d L hW0 hV0).1 (mem_lieCentralizer.1 X.2).1
    exact ⟨hrs ▸ isSS_prod (isSS_algebraMap r) (isSS_algebraMap s),
      isLieAbelian_iff_forall_commute.2 fun a ha b hb =>
        hcomm_L a (mem_lieCentralizer.1 (mem_lieCentralizer.1 ha).1).1
          b (mem_lieCentralizer.1 (mem_lieCentralizer.1 hb).1).1⟩
  let O := zeroOrbit (F := ℚ_[2]) (grpCentralizer L.glPart (1 : ↥L.glPart))
    (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient))
  have hO_reg : O ∈ NilReg _ _ := by
    refine (mk_mem_nilReg_iff (fun g hg X hX =>
      conj_mem_lieCentralizer (fun k hk _ hY => L.conj_mem_glLie hk hY) hg hX)
      ⟨0, zero_mem _, IsNilpotent.zero⟩).2 ⟨zero_mem _, IsNilpotent.zero, ?_⟩
    have hcent : ∀ X ∈ lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient),
        lieCentralizer (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)) X =
          lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient) := fun X hX =>
      le_antisymm inf_le_left fun Z hZ => mem_lieCentralizer.2
        ⟨hZ, hcomm_L X (mem_lieCentralizer.1 hX).1 Z (mem_lieCentralizer.1 hZ).1⟩
    have : Nonempty ↥(lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)) :=
      ⟨⟨0, zero_mem _⟩⟩
    unfold lieRank
    have hfun : (fun X : ↥(lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)) =>
        finrank ℚ_[2] ↥(lieCentralizer (lieCentralizer L.glLie
          (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)) (X : d.ambient))) =
        fun _ => finrank ℚ_[2] ↥(lieCentralizer L.glLie
          (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)) :=
      funext fun X => congrArg (fun M : LieSubalgebra ℚ_[2] d.ambient => finrank ℚ_[2] ↥M)
        (hcent X.1 X.2)
    rw [hfun, ciInf_const, hcent 0 (zero_mem _)]
  have hexp : HasGermExpansion L.glPart L.glLie d.bilin ψ (fun _ => 1) 1 (Pi.single O 1) := by
    refine ⟨(Set.finite_singleton O).subset fun O' hO' => by
      by_contra h; exact hO' (Pi.single_eq_of_ne h _), Set.univ, Filter.univ_mem,
      fun X _ hXc _ _ _ => ?_⟩
    rw [finsum_eq_single _ O (fun O' hO' => by rw [Pi.single_eq_of_ne hO', zero_mul]),
      Pi.single_eq_same, one_mul, jHat_zeroOrbit_eq_one _ _ _ ψ hsd hreg_all hXc]
  exact ⟨L, hnd, trivialRep ↥L.glPart, htemp, fun _ => 1, hch, hcont, Pi.single O 1, hexp, O,
    hO_reg, check_empty_flags d ψ L hW0 hV0 _ htemp.1 _ hch hcont _ hexp O⟩

end EmptyFlags

/-! ## 3. (V) Torus Levi (`gl2Data` / `gl2Levi`) -/

section GL2Levi

local notation "𝔾" => (GGPData.gl2Data (F := F))
local notation "𝐟" => (GGPData.gl2Basis (F := F))
local notation "𝕄" => (InducedCharacterCheck.gl2Flag (F := F))

/-- On `gl2Levi`, every element of `wtSpan bV wtV 0` is a multiple of `𝐟 1`. -/
private theorem gl2_mem_wtSpan_zero_iff {v : (𝔾).V} :
    v ∈ wtSpan (𝕄).bV (𝕄).wtV 0 ↔ ∃ r : F, v = r • 𝐟 1 := by
  have hwt : ∀ j : Fin 3, (𝕄).wtV (Sum.inr j) = ![(-1 : ℤ), 0, 1] j := fun j => by
    dsimp [InducedCharacterCheck.gl2Flag, GGPData.gl2Levi, GGPData.stdWt, GGPData.gl2Data]
    fin_cases j <;> decide
  constructor
  · intro hv
    have hspan : wtSpan (𝕄).bV (𝕄).wtV 0 = Submodule.span F {(𝔾).stdBasis (Sum.inr 1)} := by
      rw [wtSpan]
      congr 1
      ext w
      simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases j with j | j
        · exact j.elim0
        · rw [hwt j] at hj
          fin_cases j
          · norm_num at hj
          · rfl
          · norm_num at hj
      · rintro rfl
        exact ⟨(Sum.inr 1 : (𝕄).ιV), by change (𝕄).wtV (Sum.inr 1) = 0; rw [hwt 1]; rfl, rfl⟩
    rw [hspan, Submodule.mem_span_singleton] at hv
    obtain ⟨r, rfl⟩ := hv
    exact ⟨r, by rw [GGPData.gl2Basis_eq]; simp⟩
  · rintro ⟨r, rfl⟩
    rw [GGPData.gl2Basis_eq]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, one_smul]
    refine Submodule.smul_mem _ r (Submodule.subset_span ?_)
    exact ⟨(Sum.inr 1 : (𝕄).ιV), by change (𝕄).wtV (Sum.inr 1) = 0; rw [hwt 1]; rfl, rfl⟩

/-- On `gl2Levi`, `L.glPart = L.Mamb` (every element of `M` fixes `𝐟 1`). -/
theorem gl2Levi_glPart_eq_Mamb : (𝕄).glPart (F := F) = (𝕄).Mamb := by
  refine le_antisymm (𝕄).glPart_le fun m hm => (𝕄).mem_glPart.2 ⟨hm, ?_⟩
  rw [(𝕄).forall_wtZeroVec_iff]
  obtain ⟨mG, hmM, hm_eq⟩ := hm
  refine ⟨fun w _ => ?_, fun v hv => ?_⟩
  · rw [Subsingleton.elim w 0, map_zero]; exact Commute.zero_right _
  · obtain ⟨r, rfl⟩ := gl2_mem_wtSpan_zero_iff.1 hv
    have h1 : specP (𝔾).QV ((𝔾).snd mG) (𝐟 1) = 𝐟 1 := by
      rw [GGPData.gl2_levi_apply hmM.2 1, GGPData.gl2Eig_one hmM.2, one_smul]
    have hι := ι_specP (Q := (𝔾).QV) ((𝔾).snd mG) (𝐟 1)
    rw [h1] at hι
    have hcomm1 : ((m : (𝔾).ambientˣ) : (𝔾).ambient).2 * ι (𝔾).QV (𝐟 1) =
        ι (𝔾).QV (𝐟 1) * ((m : (𝔾).ambientˣ) : (𝔾).ambient).2 := by
      rw [← hm_eq]
      change (((𝔾).snd mG : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) * _ = _
      calc (((𝔾).snd mG : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) * ι (𝔾).QV (𝐟 1)
          = ((((𝔾).snd mG : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) * ι (𝔾).QV (𝐟 1) *
              ((((𝔾).snd mG : (CliffordAlgebra (𝔾).QV)ˣ)⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) :
                CliffordAlgebra (𝔾).QV)) *
              (((𝔾).snd mG : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) := by
            simp [mul_assoc]
        _ = ι (𝔾).QV (𝐟 1) * (((𝔾).snd mG : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) := by
            rw [← hι]
    rw [map_smul]
    exact (show Commute _ _ from hcomm1).smul_right r

/-- On `gl2Levi`, `L.glLie = L.lie` (every element of `L.lie` kills `𝐟 1` under `adV`). -/
theorem gl2Levi_glLie_eq_lie : (𝕄).glLie (F := F) = (𝕄).lie := by
  refine le_antisymm (𝕄).glLie_le fun X hX => (𝕄).mem_glLie.2 ⟨hX, ?_⟩
  rw [(𝕄).forall_wtZeroVec_iff]
  refine ⟨fun w _ => ?_, fun v hv => ?_⟩
  · rw [Subsingleton.elim w 0, map_zero]; exact Commute.zero_right _
  · obtain ⟨r, rfl⟩ := gl2_mem_wtSpan_zero_iff.1 hv
    have had1 : adV (𝔾).QV X.2 (𝐟 1) = 0 := by
      rw [InducedOrbitCheck.gl2_flagLeviLie_diag hX.2 1,
        (InducedOrbitCheck.gl2_flagLeviLie_diag_vals hX.2).1, zero_smul]
    have hcomm1 : X.2 * ι (𝔾).QV (𝐟 1) = ι (𝔾).QV (𝐟 1) * X.2 := by
      have := ι_adV hX.2.1 (𝐟 1)
      rw [had1, map_zero] at this
      exact sub_eq_zero.1 this.symm
    rw [map_smul]
    exact (show Commute _ _ from hcomm1).smul_right r

/-- **(V) On `gl2Levi`, `(restrictForm (𝕄).glLie (𝔾).bilin).Nondegenerate` holds** (axiom-free). -/
theorem gl2Levi_hnd : (restrictForm (𝕄).glLie (𝔾).bilin).Nondegenerate := by
  rw [gl2Levi_glLie_eq_lie, ← lieCentralizer_one (𝕄).lie]
  exact (𝕄).restrictForm_lieCentralizer_nondegenerate 1 (isSS_one F)

private local instance gl2Levi_glPart_locallyCompact :
    LocallyCompactSpace ↥((𝕄).glPart (F := F)) :=
  subgroup_locallyCompactSpace_of_isClosed F (𝔾).ambient (𝕄).glPart (𝕄).isClosed_glPart

/-- **(V) Axiom 4 on the torus Levi `gl2Data` / `gl2Levi` (axiom-free)**: `c O = 1` for every
irreducible unitary `ρ`, continuous character `θ`, expansion `c`, and orbit `O`. -/
theorem check_gl2Levi (ψ : NontrivialAddChar F)
    (ρ : UnitaryRep ↥(𝕄).glPart) (hρ : ρ.IsIrreducible)
    (θ : ↥(𝕄).glPart → ℂ) (hθ : IsCharacterOf ρ θ)
    (hcont : ContinuousOn θ (regularSet (𝕄).glPart (𝕄).glLie))
    (c : NilOrbit (grpCentralizer (𝕄).glPart (1 : ↥(𝕄).glPart))
      (lieCentralizer (𝕄).glLie (((1 : ↥(𝕄).glPart) : (𝔾).ambientˣ) : (𝔾).ambient)) → ℂ)
    (hc : HasGermExpansion (𝕄).glPart (𝕄).glLie (𝔾).bilin ψ θ 1 c)
    (O : NilOrbit (grpCentralizer (𝕄).glPart (1 : ↥(𝕄).glPart))
      (lieCentralizer (𝕄).glLie (((1 : ↥(𝕄).glPart) : (𝔾).ambientˣ) : (𝔾).ambient))) :
    c O = 1 := by
  refine check_rodier_glPart_of_comm (𝔾) ψ 𝕄 gl2Levi_hnd
    (fun a b => ?_) (fun X hX Y hY => ?_) (fun g => ?_) (fun X hX => ?_) (fun X hX hn => ?_)
    ρ hρ θ hθ hcont c hc O
  · have h := InducedCharacterCheck.gl2_Mamb_comm ⟨a.1, (𝕄).glPart_le a.2⟩ ⟨b.1, (𝕄).glPart_le b.2⟩
    exact Subtype.ext (congrArg (fun m : ↥(𝕄).Mamb => (m : (𝔾).ambientˣ)) h)
  · exact InducedOrbitCheck.gl2_levi_lie_comm ((𝕄).glLie_le hX) ((𝕄).glLie_le hY)
  · obtain ⟨mG, hmM, hm_eq⟩ := (𝕄).glPart_le g.2
    obtain ⟨s, e, hV⟩ := InducedCharacterCheck.gl2_flagLevi_eq_scalar_mul_torus hmM.2
    obtain ⟨a, ha⟩ := toy_gspinW_mem_range (K := F) ((𝔾).fst mG)
    have hval : ((g : (𝔾).ambientˣ) : (𝔾).ambient) =
        (algebraMap F _ (a : F),
          algebraMap F _ (s : F) * ((GGPData.gl2Torus e : (CliffordAlgebra (𝔾).QV)ˣ) :
            CliffordAlgebra (𝔾).QV)) := by
      rw [← hm_eq]
      refine Prod.ext ?_ ?_
      · change (((𝔾).fst mG : (CliffordAlgebra (𝔾).QW)ˣ) : CliffordAlgebra (𝔾).QW) = _
        rw [← ha]; rfl
      · change (((𝔾).snd mG : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) = _
        rw [hV]; rfl
    rw [hval]
    refine isSS_prod (isSS_algebraMap (a : F)) (isSS_mul_of_commute (Algebra.commutes (s : F) _)
      (isSS_algebraMap (s : F)) ?_)
    by_cases he : (e : F) = 1
    · have : e = 1 := Units.ext he
      rw [this, GGPData.gl2Torus_val]; simp [isSS_one]
    · simpa [GGPData.gl2_inr_val] using
        isSS_algHom (AlgHom.snd F (CliffordAlgebra (𝔾).QW) (CliffordAlgebra (𝔾).QV))
          (GGPData.gl2_isSS_torus he)
  · have hXlie := (𝕄).glLie_le hX
    obtain ⟨rW, hrW⟩ := eq_algebraMap_of_adV_eq_zero (𝔾).nondeg hXlie.1.1
      (LinearMap.ext fun v => Subsingleton.elim _ _)
    set b := 𝐟.repr (adV (𝔾).QV X.2 (𝐟 0)) 0
    have hvals := InducedOrbitCheck.gl2_flagLeviLie_diag_vals hXlie.2
    have had : adV (𝔾).QV (X.2 - b • GGPData.gl2E) = 0 := by
      refine 𝐟.ext fun j => ?_
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        sub_eq_zero, InducedOrbitCheck.gl2_flagLeviLie_diag hXlie.2 j]
      fin_cases j
      · have h0 : adV (𝔾).QV (GGPData.gl2E (F := F)) (𝐟 0) = 𝐟 0 := by
          rw [GGPData.gl2E, adV_ι_mul_ι, GGPData.gl2_polar, GGPData.gl2_polar]; simp
        simp [h0, b]
      · have h1 : adV (𝔾).QV (GGPData.gl2E (F := F)) (𝐟 1) = 0 := by
          rw [GGPData.gl2E, adV_ι_mul_ι, GGPData.gl2_polar, GGPData.gl2_polar]; simp
        simp [h1, hvals.1]
      · have h2 : adV (𝔾).QV (GGPData.gl2E (F := F)) (𝐟 2) = -(𝐟 2) := by
          rw [GGPData.gl2E, adV_ι_mul_ι, GGPData.gl2_polar, GGPData.gl2_polar]; simp
        simp [h2, show 𝐟.repr (adV (𝔾).QV X.2 (𝐟 2)) 2 = -b from by
          dsimp [b]; rw [hvals.2, neg_neg], neg_smul]
    obtain ⟨rV, hrV⟩ := eq_algebraMap_of_adV_eq_zero (𝔾).nondeg_QV
      (sub_mem hXlie.2.1 ((gspin _).smul_mem _ (ι_mul_ι_mem_gspin _ _ _))) had
    refine isSS_prod (hrW ▸ isSS_algebraMap rW) ?_
    rw [eq_add_of_sub_eq hrV]
    refine isSS_add_of_commute (Algebra.commutes rV _) (isSS_algebraMap rV) ?_
    by_cases hb : b = 0
    · rw [hb, zero_smul]; exact isSS_zero F
    · have hcop : IsCoprime (Polynomial.X : Polynomial F) (Polynomial.X - Polynomial.C b) :=
        ⟨Polynomial.C b⁻¹, -Polynomial.C b⁻¹, by
          simp [mul_sub, ← map_mul, inv_mul_cancel₀ hb]⟩
      have hE2 : GGPData.gl2E (F := F) * GGPData.gl2E = GGPData.gl2E := GGPData.gl2E_mul_self
      refine isSS_of_aeval_eq_zero (p := Polynomial.X * (Polynomial.X - Polynomial.C b))
        (Polynomial.separable_X.mul Polynomial.separable_X_sub_C hcop).squarefree ?_
      change Polynomial.aeval (b • GGPData.gl2E (F := F))
          (Polynomial.X * (Polynomial.X - Polynomial.C b)) = 0
      simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, mul_sub,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
        hE2, mul_one, sub_self]
  · exact InducedOrbitCheck.gl2_levi_part_eq_zero_of_isNilpotent_add ((𝕄).glLie_le hX)
      (zero_mem _) (by simpa using hn)

end GL2Levi

/-! ## 4. (V) `hnd` from any Levi map, and uniqueness of regular germs on `C` -/

section LeviMapChecks

/-- **(V) `hnd` is satisfiable whenever there is a Levi map `Φ`**: `L.glLie` is nondegenerate for
`d.bilin` (`isIdealSum_levi`, `restrictForm_nondegenerate_left`, `restrictForm_glLie_nondegenerate`). -/
theorem hnd_glPart {d d' : GGPData F} {L : d.FlagLeviDatum}
    {Φ : d'.ambient →ₐ[F] d.ambient} (hΦ : L.IsLeviMap Φ) :
    (restrictForm L.glLie d.bilin).Nondegenerate :=
  GGPData.FlagLeviDatum.IsLeviMap.restrictForm_glLie_nondegenerate
    ((hΦ.isIdealSum_levi 1).restrictForm_nondegenerate_left
      (hΦ.forall_bilin_glLieZero_lieMap 1)
      (L.restrictForm_lieCentralizer_nondegenerate (hΦ.grpHom 1) (isSS_algHom Φ (isSS_one F))))

/-- **(V) Uniqueness of regular germs on `C` (without `rodier_germ_one_glPart`)**: if `θ(c · ι g)
= θC c * θ' g` on regular elements and `θ'` has an expansion at a regular `g₀` with `θ' g₀ ≠ 0`,
then any two expansions `c₁, c₂` of `θC` at `1` agree on `NilReg` (via
`hasGermExpansion_levi_prod` and `germ_unique_levi`).  Hence the `∀ c` quantification in
`rodier_germ_one_glPart` asserts nothing beyond `germ_unique_levi`. -/
theorem germ_unique_glPart {d d' : GGPData F} {L : d.FlagLeviDatum}
    {Φ : d'.ambient →ₐ[F] d.ambient} (hΦ : L.IsLeviMap Φ) (ψ : NontrivialAddChar F)
    {θ : ↥L.Mamb → ℂ} {θC : ↥L.glPart → ℂ} {θ' : ↥d'.G → ℂ}
    (hθ : ∀ c ∈ regularSet L.glPart L.glLie, ∀ g ∈ regularSet d'.G d'.lie,
      θ (Subgroup.inclusion L.glPart_le c * hΦ.grpHom g) = θC c * θ' g)
    {g₀ : ↥d'.G} (hg₀ : g₀ ∈ regularSet d'.G d'.lie) (h0 : θ' g₀ ≠ 0)
    {c' : NilOrbit (grpCentralizer d'.G g₀)
      (lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient)) → ℂ}
    (h' : HasGermExpansion d'.G d'.lie d'.bilin ψ θ' g₀ c')
    {c₁ c₂ : NilOrbit (grpCentralizer L.glPart (1 : ↥L.glPart))
      (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)) → ℂ}
    (hc₁ : HasGermExpansion L.glPart L.glLie d.bilin ψ θC 1 c₁)
    (hc₂ : HasGermExpansion L.glPart L.glLie d.bilin ψ θC 1 c₂) :
    ∀ O ∈ NilReg (grpCentralizer L.glPart (1 : ↥L.glPart))
        (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)),
      c₁ O = c₂ O := by
  intro O hO
  -- At regular `g₀`, `𝔤'_{g₀}` is abelian with sole (regular) orbit `O₂ = 0`, and `c' O₂ = θ' g₀ ≠ 0`.
  let O₂ := zeroOrbit (F := F) (grpCentralizer d'.G g₀)
    (lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient))
  have hreg_g₀ : ∀ X : ↥(lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient)),
      IsRegularSS (lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient)) (X : d'.ambient) :=
    fun X => d'.isRegularSS_lieCentralizer_of_mem_regularSet hg₀ X.2
  have hsub₂ : Subsingleton (NilOrbit (grpCentralizer d'.G g₀)
      (lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient))) := ⟨fun a b => by
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    have ha0 : a.1 = 0 := eq_zero_of_isSS_of_isNilpotent (hreg_g₀ ⟨a.1, a.2.1⟩).1 a.2.2
    have hb0 : b.1 = 0 := eq_zero_of_isSS_of_isNilpotent (hreg_g₀ ⟨b.1, b.2.1⟩).1 b.2.2
    exact Quotient.sound ⟨1, Subgroup.one_mem _, by simp [ha0, hb0]⟩⟩
  have hO₂_reg : O₂ ∈ NilReg _ _ := by
    refine (mk_mem_nilReg_iff (fun g hg X hX =>
      conj_mem_lieCentralizer d'.conj_mem_lie_of_mem hg hX)
      ⟨0, zero_mem _, IsNilpotent.zero⟩).2 ⟨zero_mem _, IsNilpotent.zero, ?_⟩
    have hab := isLieAbelian_iff_forall_commute.1 hg₀.2
    have hcent : ∀ X ∈ lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient),
        lieCentralizer (lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient)) X =
          lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient) := fun X hX =>
      le_antisymm inf_le_left fun Z hZ => mem_lieCentralizer.2 ⟨hZ, hab X hX Z hZ⟩
    have : Nonempty ↥(lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient)) := ⟨⟨0, zero_mem _⟩⟩
    unfold lieRank
    have hfun : (fun X : ↥(lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient)) =>
        finrank F ↥(lieCentralizer (lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient))
          (X : d'.ambient))) =
        fun _ => finrank F ↥(lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient)) :=
      funext fun X => congrArg (fun M : LieSubalgebra F d'.ambient => finrank F ↥M)
        (hcent X.1 X.2)
    rw [hfun, ciInf_const, hcent 0 (zero_mem _)]
  have hsd₂ : ∃ μ, IsSelfDual μ (restrictForm
      (lieCentralizer d'.lie ((g₀ : d'.ambientˣ) : d'.ambient)) d'.bilin) ψ :=
    ⟨_, isSelfDual_selfDualHaar_of_nondegenerate _
      (restrictForm_lieCentralizer_nondegenerate d' g₀ hg₀.1) ψ⟩
  have hc'O₂ : c' O₂ = θ' g₀ := by
    obtain ⟨-, ω', hω', hexp'⟩ := h'
    have hval := hexp' 0 (mem_of_mem_nhds hω') (zero_mem _) (hreg_g₀ 0) g₀
      (by rw [expA_zero_eq_one, mul_one])
    rw [finsum_eq_single _ O₂ (fun O' hO' => (hO' (Subsingleton.elim _ _)).elim),
      jHat_zeroOrbit_eq_one _ _ _ ψ hsd₂ hreg_g₀ (zero_mem _), mul_one] at hval
    exact hval.symm
  -- Lift both expansions to `M` at `hΦ.grpHom g₀` and apply `germ_unique_levi`.
  have hexp₁ := hΦ.hasGermExpansion_levi_prod ψ g₀ hg₀.1 hθ hc₁ h'
  have hexp₂ := hΦ.hasGermExpansion_levi_prod ψ g₀ hg₀.1 hθ hc₂ h'
  have hyss : IsSS F (((hΦ.grpHom g₀ : ↥L.Mamb) : d.ambientˣ) : d.ambient) :=
    isSS_algHom Φ hg₀.1
  have hu := germ_unique_levi d L ψ θ (hΦ.grpHom g₀) hyss
    (L.restrictForm_lieCentralizer_nondegenerate _ hyss) _ _ hexp₁ hexp₂
    (hΦ.nilOrbitProd g₀ (O, O₂)) ((hΦ.nilOrbitProd_mem_nilReg_iff g₀ O O₂).2 ⟨hO, hO₂_reg⟩)
  simp only [Equiv.symm_apply_apply] at hu
  exact mul_right_cancel₀ (hc'O₂.symm ▸ h0) hu

end LeviMapChecks

/-! ## 5. (V) Sharpness of `IsTempered` on a `GL₂`-step (`split4Data`) -/

section GL2StepSharpness

local notation "𝕊" => (split4Data (F := F))

/-- Weight grading on `split4Data.W = F⁴` with weights `(1, -1, 1, -1)` (a 2-dim isotropic flag
step `span {e₀, e₂}`, giving a `GL₂` Levi factor in `L.glPart`). -/
private theorem split4_isWtGradingW :
    IsWtGrading (𝕊).QW (Pi.basisFun F (Fin 4)) (![(1 : ℤ), -1, 1, -1]) 1 where
  orth i j hij := by
    have hp : QuadraticMap.polar (𝕊).QW (Pi.basisFun F (Fin 4) i) (Pi.basisFun F (Fin 4) j) =
        2 * bform (𝕊).QW (Pi.basisFun F (Fin 4) i) (Pi.basisFun F (Fin 4) j) :=
      polar_eq_two_mul_bform (𝕊).QW _ _
    have h0 : QuadraticMap.polar (𝕊).QW (Pi.basisFun F (Fin 4) i) (Pi.basisFun F (Fin 4) j) = 0 := by
      change QuadraticMap.polar (split4Form (F := F)) _ _ = 0
      rw [polar_split4Form]
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rw [h0] at hp
    exact (mul_eq_zero.1 hp.symm).resolve_left two_ne_zero
  sum_wt := by decide
  wt_le j := by fin_cases j <;> decide
  exists_wt_eq w h1 h2 := ⟨0, by simp; omega⟩

/-- The flag Levi datum on `split4Data` with a 2-dim isotropic flag on `W` (`GL₂`-step) and empty
flag on `V`. -/
def split4GL2Levi : (𝕊).FlagLeviDatum where
  FW := split4_isWtGradingW.flag (𝕊).nondeg
  FV := (IsWtGrading.zero (𝕊).QV (𝕊).stdBasis).flag (𝕊).nondeg_QV
  ιW := Fin 4
  ιV := Fin (𝕊).m ⊕ Fin (2 * (𝕊).r + 1)
  bW := Pi.basisFun F (Fin 4)
  wtW := ![(1 : ℤ), -1, 1, -1]
  bV := (𝕊).stdBasis
  wtV := 0
  hsW := split4_isWtGradingW.isFlagSplitting_flag (𝕊).nondeg
  hsV := (IsWtGrading.zero (𝕊).QV (𝕊).stdBasis).isFlagSplitting_flag (𝕊).nondeg_QV

local notation "𝕃₄" => (split4GL2Levi (F := F))

private local instance split4GL2_glPart_locallyCompact :
    LocallyCompactSpace ↥((𝕃₄).glPart (F := F)) :=
  subgroup_locallyCompactSpace_of_isClosed F (𝕊).ambient (𝕃₄).glPart (𝕃₄).isClosed_glPart

/-- On `split4GL2Levi`, `wtSpan bW wtW 0 = ⊥` and `wtSpan bV wtV 0 = ⊤`. -/
private theorem split4GL2_wtSpan_W : wtSpan (𝕃₄).bW (𝕃₄).wtW 0 = ⊥ := by
  rw [wtSpan, show {i : (𝕃₄).ιW | (𝕃₄).wtW i = 0} = ∅ from Set.eq_empty_of_forall_notMem fun i => by
    change ![(1 : ℤ), -1, 1, -1] i ≠ 0; fin_cases i <;> decide, Set.image_empty, Submodule.span_empty]

private theorem split4GL2_wtSpan_V : wtSpan (𝕃₄).bV (𝕃₄).wtV 0 = ⊤ := by
  rw [wtSpan, show {j | (𝕃₄).wtV j = 0} = Set.univ from Set.eq_univ_of_forall fun _ => rfl,
    Set.image_univ, Basis.span_eq]

/-- `X ∈ (𝕃₄).glLie ↔ X.1 ∈ flagLeviLie QW bW wtW ∧ ∃ r, X.2 = algebraMap F _ r`. -/
theorem split4GL2_mem_glLie_iff {X : (𝕊).ambient} :
    X ∈ (𝕃₄).glLie ↔
      X.1 ∈ flagLeviLie (𝕊).QW (𝕃₄).bW (𝕃₄).wtW ∧ ∃ r : F, X.2 = algebraMap F _ r := by
  rw [(𝕃₄).mem_glLie, (𝕃₄).forall_wtZeroVec_iff]
  constructor
  · rintro ⟨⟨hX1, hX2⟩, -, hcV⟩
    refine ⟨hX1, ?_⟩
    have hadV : adV (𝕊).QV X.2 = 0 := LinearMap.ext fun v =>
      ι_injective (𝕊).QV (by
        rw [LinearMap.zero_apply, map_zero, ι_adV hX2.1]
        exact sub_eq_zero.2 (hcV v ((split4GL2_wtSpan_V (F := F)) ▸ trivial)).eq)
    exact eq_algebraMap_of_adV_eq_zero (𝕊).nondeg_QV hX2.1 hadV
  · rintro ⟨hX1, r, hr⟩
    refine ⟨⟨hX1, ?_⟩, fun w hw => ?_, fun v _ => ?_⟩
    · rw [hr]
      refine ⟨?_, fun w => by simp [adV_algebraMap]⟩
      rw [Algebra.algebraMap_eq_smul_one]
      exact (gspin (𝕊).QV).smul_mem r (one_mem_gspin (𝕊).QV)
    · rw [split4GL2_wtSpan_W, Submodule.mem_bot] at hw
      rw [hw, map_zero]; exact Commute.zero_right _
    · rw [hr]; exact Algebra.commutes r _

/-- **(V) `(restrictForm (𝕃₄).glLie (𝕊).bilin).Nondegenerate` holds** (axiom-free). -/
theorem split4GL2_hnd : (restrictForm (𝕃₄).glLie (𝕊).bilin).Nondegenerate := by
  have hLnd := (𝕃₄).restrictForm_lieCentralizer_nondegenerate 1 (isSS_one F)
  change (restrictForm (lieCentralizer (𝕃₄).lie 1) (𝕊).bilin).Nondegenerate at hLnd
  rw [lieCentralizer_one] at hLnd
  have key : ∀ X ∈ (𝕃₄).glLie, (∀ Y ∈ (𝕃₄).glLie, (𝕊).bilin X Y = 0) → X = 0 := by
    intro X hX h
    obtain ⟨hX1, r, hr⟩ := split4GL2_mem_glLie_iff.1 hX
    have hr0 : r = 0 := by
      have h01 := h (0, 1) (split4GL2_mem_glLie_iff.2 ⟨zero_mem _, 1, (map_one _).symm⟩)
      rw [GGPData.bilin_eq_scalarTrace, hr] at h01
      simp only [Prod.fst_mul, Prod.snd_mul, mul_zero, mul_one, map_zero, scalarTrace_algebraMap,
        zero_add] at h01
      exact (mul_eq_zero.1 h01).resolve_left (pow_ne_zero _ two_ne_zero)
    have hX2 : X.2 = 0 := by rw [hr, hr0, map_zero]
    have hX10 : X.1 = 0 := by
      have hX1_lie : (X.1, (0 : CliffordAlgebra (𝕊).QV)) ∈ (𝕃₄).lie := ⟨hX1, zero_mem _⟩
      have hL0 : (⟨(X.1, 0), hX1_lie⟩ : ↥(𝕃₄).lie) = 0 := by
        refine hLnd.1 _ fun Y => ?_
        have hY1 : (Y.1.1, (0 : CliffordAlgebra (𝕊).QV)) ∈ (𝕃₄).glLie :=
          split4GL2_mem_glLie_iff.2 ⟨Y.2.1, 0, (map_zero _).symm⟩
        have hXY := h _ hY1
        change (𝕊).bilin (X.1, 0) Y.1 = 0
        rw [GGPData.bilin_eq_scalarTrace] at hXY ⊢
        simpa [hX2] using hXY
      exact congrArg (fun z : ↥(𝕃₄).lie => z.1.1) hL0
    exact Prod.ext hX10 hX2
  refine ⟨fun X h => Subtype.ext (key X.1 X.2 fun Y hY => h ⟨Y, hY⟩),
    fun X h => Subtype.ext (key X.1 X.2 fun Y hY => ?_)⟩
  rw [ggp_bilin_symm]; exact h ⟨Y, hY⟩

/-- Standard basis vectors of `F⁴`. -/
private abbrev b4 (i : Fin 4) : Fin 4 → F := Pi.basisFun F (Fin 4) i

/-- The nonzero nilpotent element `N₀ = (ι(e₀) ι(e₃), 0) ∈ (𝕃₄).glLie` (acts as `e₂ ↦ e₀`,
`e₁ ↦ -e₃`, `e₀, e₃ ↦ 0` on `W`). -/
def split4N0W : CliffordAlgebra (𝕊).QW := ι (𝕊).QW (b4 0) * ι (𝕊).QW (b4 3)

def split4N0 : (𝕊).ambient := (split4N0W, 0)

private theorem split4N0W_adV (j : Fin 4) :
    adV (𝕊).QW (split4N0W (F := F)) (b4 j) =
      ![0, -(b4 3), b4 0, 0] j := by
  rw [split4N0W, adV_ι_mul_ι]
  change QuadraticMap.polar (split4Form (F := F)) (b4 3) (b4 j) • b4 0 -
      QuadraticMap.polar (split4Form (F := F)) (b4 0) (b4 j) • b4 3 = _
  rw [polar_split4Form, polar_split4Form]
  fin_cases j <;> simp [b4]

private theorem split4N0_mem_glLie : split4N0 (F := F) ∈ (𝕃₄).glLie := by
  refine split4GL2_mem_glLie_iff.2 ⟨⟨ι_mul_ι_mem_gspin _ _ _, fun w => ?_⟩, 0, (map_zero _).symm⟩
  refine (Pi.basisFun F (Fin 4)).ext fun j => ?_
  change adV (𝕊).QW split4N0W (wtProj (𝕃₄).bW (𝕃₄).wtW w ((𝕃₄).bW (j : (𝕃₄).ιW))) =
    wtProj (𝕃₄).bW (𝕃₄).wtW w (adV (𝕊).QW split4N0W (b4 j))
  rw [wtProj_basis (b := (𝕃₄).bW) (wt := (𝕃₄).wtW) w (j : (𝕃₄).ιW)]
  match j with
  | 0 =>
    have h0 : adV (𝕊).QW (split4N0W (F := F)) (b4 0) = 0 := split4N0W_adV 0
    change adV (𝕊).QW split4N0W (if (1 : ℤ) = w then b4 0 else 0) =
      wtProj (𝕃₄).bW (𝕃₄).wtW w (adV (𝕊).QW split4N0W (b4 0))
    rw [h0, map_zero]
    split_ifs
    · exact h0
    · exact map_zero _
  | 1 =>
    have h1 : adV (𝕊).QW (split4N0W (F := F)) (b4 1) = -(b4 3) := split4N0W_adV 1
    change adV (𝕊).QW split4N0W (if (-1 : ℤ) = w then b4 1 else 0) =
      wtProj (𝕃₄).bW (𝕃₄).wtW w (adV (𝕊).QW split4N0W (b4 1))
    rw [h1, map_neg]
    dsimp only [split4GL2Levi]
    rw [wtProj_basis]
    change adV (𝕊).QW split4N0W (if (-1 : ℤ) = w then b4 1 else 0) = -(if (-1 : ℤ) = w then b4 3 else 0)
    split_ifs
    · exact h1
    · simp
  | 2 =>
    have h2 : adV (𝕊).QW (split4N0W (F := F)) (b4 2) = b4 0 := split4N0W_adV 2
    change adV (𝕊).QW split4N0W (if (1 : ℤ) = w then b4 2 else 0) =
      wtProj (𝕃₄).bW (𝕃₄).wtW w (adV (𝕊).QW split4N0W (b4 2))
    rw [h2]
    dsimp only [split4GL2Levi]
    rw [wtProj_basis]
    change adV (𝕊).QW split4N0W (if (1 : ℤ) = w then b4 2 else 0) = if (1 : ℤ) = w then b4 0 else 0
    split_ifs
    · exact h2
    · simp
  | 3 =>
    have h3 : adV (𝕊).QW (split4N0W (F := F)) (b4 3) = 0 := split4N0W_adV 3
    change adV (𝕊).QW split4N0W (if (-1 : ℤ) = w then b4 3 else 0) =
      wtProj (𝕃₄).bW (𝕃₄).wtW w (adV (𝕊).QW split4N0W (b4 3))
    rw [h3, map_zero]
    split_ifs
    · exact h3
    · exact map_zero _

private theorem split4N0_isNilpotent : IsNilpotent (split4N0 (F := F)) := by
  refine ⟨2, Prod.ext ?_ (by simp [split4N0])⟩
  rw [pow_two]
  change split4N0W (F := F) * split4N0W = 0
  have h30 : ι (𝕊).QW (b4 3) * ι (𝕊).QW (b4 0) = -(ι (𝕊).QW (b4 0) * ι (𝕊).QW (b4 3)) := by
    have h := ι_mul_ι_add_swap (Q := (𝕊).QW) (b4 3) (b4 0)
    have hp : QuadraticMap.polar (𝕊).QW (b4 3) (b4 0) = 0 := by
      change QuadraticMap.polar (split4Form (F := F)) _ _ = 0
      rw [polar_split4Form]; simp [b4]
    rw [hp, map_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have h00 : ι (𝕊).QW (b4 0) * ι (𝕊).QW (b4 0) = 0 := by
    rw [ι_sq_scalar]; change algebraMap F _ (split4Form (b4 0)) = 0
    simp [split4Form_apply, b4]
  calc split4N0W * split4N0W
      = ι (𝕊).QW (b4 0) * (ι (𝕊).QW (b4 3) * ι (𝕊).QW (b4 0)) * ι (𝕊).QW (b4 3) := by
        simp only [split4N0W, mul_assoc]
    _ = -((ι (𝕊).QW (b4 0) * ι (𝕊).QW (b4 0)) * (ι (𝕊).QW (b4 3) * ι (𝕊).QW (b4 3))) := by
        rw [h30]; noncomm_ring
    _ = 0 := by rw [h00, zero_mul, neg_zero]

private theorem split4N0_ne_zero : split4N0 (F := F) ≠ 0 := fun h => by
  have h1 := congrArg (fun X : (𝕊).ambient => adV (𝕊).QW X.1 (b4 2)) h
  change adV (𝕊).QW (split4N0W (F := F)) (b4 2) = adV (𝕊).QW 0 (b4 2) at h1
  rw [split4N0W_adV 2] at h1
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_zero,
    LinearMap.zero_apply] at h1
  exact (one_ne_zero : (1 : F) ≠ 0) (by simpa [b4] using congrFun h1 0)

/-- The `GL₂`-scalar generator `H_I = (ι(e₀) ι(e₁) + ι(e₂) ι(e₃), 0) ∈ Z((𝕃₄).glLie)`. -/
private def split4HIW : CliffordAlgebra (𝕊).QW :=
  ι (𝕊).QW (b4 0) * ι (𝕊).QW (b4 1) + ι (𝕊).QW (b4 2) * ι (𝕊).QW (b4 3)

private theorem split4HIW_adV (j : Fin 4) :
    adV (𝕊).QW (split4HIW (F := F)) (b4 j) = ![b4 0, -(b4 1), b4 2, -(b4 3)] j := by
  rw [split4HIW, map_add, LinearMap.add_apply, adV_ι_mul_ι, adV_ι_mul_ι]
  change (QuadraticMap.polar (split4Form (F := F)) (b4 1) (b4 j) • b4 0 -
      QuadraticMap.polar (split4Form (F := F)) (b4 0) (b4 j) • b4 1) +
    (QuadraticMap.polar (split4Form (F := F)) (b4 3) (b4 j) • b4 2 -
      QuadraticMap.polar (split4Form (F := F)) (b4 2) (b4 j) • b4 3) = _
  rw [polar_split4Form, polar_split4Form, polar_split4Form, polar_split4Form]
  fin_cases j <;> simp [b4]

private theorem split4HI_mem_glLie : ((split4HIW (F := F), 0) : (𝕊).ambient) ∈ (𝕃₄).glLie := by
  refine split4GL2_mem_glLie_iff.2 ⟨⟨add_mem (ι_mul_ι_mem_gspin _ _ _) (ι_mul_ι_mem_gspin _ _ _),
    fun w => ?_⟩, 0, (map_zero _).symm⟩
  refine (Pi.basisFun F (Fin 4)).ext fun j => ?_
  change adV (𝕊).QW split4HIW (wtProj (𝕃₄).bW (𝕃₄).wtW w ((𝕃₄).bW (j : (𝕃₄).ιW))) =
    wtProj (𝕃₄).bW (𝕃₄).wtW w (adV (𝕊).QW split4HIW (b4 j))
  rw [wtProj_basis (b := (𝕃₄).bW) (wt := (𝕃₄).wtW) w (j : (𝕃₄).ιW)]
  match j with
  | 0 =>
    have h0 : adV (𝕊).QW (split4HIW (F := F)) (b4 0) = b4 0 := split4HIW_adV 0
    rw [h0]; dsimp only [split4GL2Levi]; rw [wtProj_basis]
    change adV (𝕊).QW split4HIW (if (1 : ℤ) = w then b4 0 else 0) = if (1 : ℤ) = w then b4 0 else 0
    split_ifs
    · exact h0
    · exact map_zero _
  | 1 =>
    have h1 : adV (𝕊).QW (split4HIW (F := F)) (b4 1) = -(b4 1) := split4HIW_adV 1
    rw [h1, map_neg]; dsimp only [split4GL2Levi]; rw [wtProj_basis]
    change adV (𝕊).QW split4HIW (if (-1 : ℤ) = w then b4 1 else 0) = -(if (-1 : ℤ) = w then b4 1 else 0)
    split_ifs
    · exact h1
    · simp
  | 2 =>
    have h2 : adV (𝕊).QW (split4HIW (F := F)) (b4 2) = b4 2 := split4HIW_adV 2
    rw [h2]; dsimp only [split4GL2Levi]; rw [wtProj_basis]
    change adV (𝕊).QW split4HIW (if (1 : ℤ) = w then b4 2 else 0) = if (1 : ℤ) = w then b4 2 else 0
    split_ifs
    · exact h2
    · exact map_zero _
  | 3 =>
    have h3 : adV (𝕊).QW (split4HIW (F := F)) (b4 3) = -(b4 3) := split4HIW_adV 3
    rw [h3, map_neg]; dsimp only [split4GL2Levi]; rw [wtProj_basis]
    change adV (𝕊).QW split4HIW (if (-1 : ℤ) = w then b4 3 else 0) = -(if (-1 : ℤ) = w then b4 3 else 0)
    split_ifs
    · exact h3
    · simp

/-- Helper: weight-`w` projection of a vector `v : Fin 4 → F` on `split4GL2Levi` zeroes coordinates
whose weight differs from `w`. -/
private theorem split4_wtProj_coord {w : ℤ} {v : Fin 4 → F}
    (hv : wtProj (𝕃₄).bW (𝕃₄).wtW w v = v) (i : Fin 4)
    (hi : (![(1 : ℤ), -1, 1, -1] i) ≠ w) : v i = 0 := by
  dsimp only [split4GL2Levi] at hv
  have hsum := ((Pi.basisFun F (Fin 4)).sum_repr v).symm
  have h1 : (wtProj (Pi.basisFun F (Fin 4)) ![(1 : ℤ), -1, 1, -1] w v) i = v i := congrFun hv i
  conv_lhs at h1 => rw [hsum]
  rw [map_sum, Fin.sum_univ_four] at h1
  simp only [map_smul, wtProj_basis, Pi.basisFun_repr, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at h1
  match i with
  | 0 => split_ifs at h1 <;> simp [hi] at h1 <;> first | exact h1.symm | contradiction
  | 1 => split_ifs at h1 <;> simp [hi] at h1 <;> first | exact h1.symm | contradiction
  | 2 => split_ifs at h1 <;> simp [hi] at h1 <;> first | exact h1.symm | contradiction
  | 3 => split_ifs at h1 <;> simp [hi] at h1 <;> first | exact h1.symm | contradiction

/-- Helper: for `X ∈ flagLeviLie QW bW wtW` on `split4GL2Levi`, `adV X` preserves the `+1` and `-1`
weight spaces. -/
private theorem split4_wt_entries {X : CliffordAlgebra (𝕊).QW}
    (hX : X ∈ flagLeviLie (𝕊).QW (𝕃₄).bW (𝕃₄).wtW) :
    (adV (𝕊).QW X (b4 0) 1 = 0 ∧ adV (𝕊).QW X (b4 0) 3 = 0) ∧
    (adV (𝕊).QW X (b4 2) 1 = 0 ∧ adV (𝕊).QW X (b4 2) 3 = 0) ∧
    (adV (𝕊).QW X (b4 1) 0 = 0 ∧ adV (𝕊).QW X (b4 1) 2 = 0) ∧
    (adV (𝕊).QW X (b4 3) 0 = 0 ∧ adV (𝕊).QW X (b4 3) 2 = 0) := by
  have hwt : ∀ j : Fin 4,
      wtProj (𝕃₄).bW (𝕃₄).wtW (![(1 : ℤ), -1, 1, -1] j) (adV (𝕊).QW X (b4 j)) =
        adV (𝕊).QW X (b4 j) := fun j => by
    let j' : (𝕃₄).ιW := j
    have h := LinearMap.congr_fun (hX.2 ((𝕃₄).wtW j')) ((𝕃₄).bW j')
    simp only [LinearMap.comp_apply] at h
    rw [wtProj_basis (b := (𝕃₄).bW) (wt := (𝕃₄).wtW), if_pos rfl] at h
    exact h.symm
  exact ⟨⟨split4_wtProj_coord (hwt 0) 1 (by decide), split4_wtProj_coord (hwt 0) 3 (by decide)⟩,
    ⟨split4_wtProj_coord (hwt 2) 1 (by decide), split4_wtProj_coord (hwt 2) 3 (by decide)⟩,
    ⟨split4_wtProj_coord (hwt 1) 0 (by decide), split4_wtProj_coord (hwt 1) 2 (by decide)⟩,
    ⟨split4_wtProj_coord (hwt 3) 0 (by decide), split4_wtProj_coord (hwt 3) 2 (by decide)⟩⟩

private theorem split4_adV_skew_entries {X : CliffordAlgebra (𝕊).QW}
    (hX : X ∈ flagLeviLie (𝕊).QW (𝕃₄).bW (𝕃₄).wtW) :
    adV (𝕊).QW X (b4 1) 1 = -(adV (𝕊).QW X (b4 0) 0) ∧
    adV (𝕊).QW X (b4 1) 3 = -(adV (𝕊).QW X (b4 2) 0) ∧
    adV (𝕊).QW X (b4 3) 1 = -(adV (𝕊).QW X (b4 0) 2) ∧
    adV (𝕊).QW X (b4 3) 3 = -(adV (𝕊).QW X (b4 2) 2) := by
  have hpol : ∀ u w, QuadraticMap.polar (𝕊).QW (adV (𝕊).QW X u) w =
      -QuadraticMap.polar (𝕊).QW u (adV (𝕊).QW X w) := fun u w => by
    have h := bform_adV hX.1 u w
    rw [polar_eq_two_mul_bform, polar_eq_two_mul_bform]; linear_combination 2 * h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hpol (b4 1) (b4 0); rw [polar_split4Form, polar_split4Form] at h
    simp only [b4, Pi.basisFun_apply] at h ⊢; simp at h; linear_combination h
  · have h := hpol (b4 1) (b4 2); rw [polar_split4Form, polar_split4Form] at h
    simp only [b4, Pi.basisFun_apply] at h ⊢; simp at h; linear_combination h
  · have h := hpol (b4 3) (b4 0); rw [polar_split4Form, polar_split4Form] at h
    simp only [b4, Pi.basisFun_apply] at h ⊢; simp at h; linear_combination h
  · have h := hpol (b4 3) (b4 2); rw [polar_split4Form, polar_split4Form] at h
    simp only [b4, Pi.basisFun_apply] at h ⊢; simp at h; linear_combination h

private theorem split4HI_comm {Z : (𝕊).ambient} (hZ : Z ∈ (𝕃₄).glLie) :
    ((split4HIW (F := F), 0) : (𝕊).ambient) * Z = Z * (split4HIW, 0) := by
  obtain ⟨hZ1, -, -⟩ := split4GL2_mem_glLie_iff.1 hZ
  refine Prod.ext ?_ (by simp)
  refine commute_of_adV_commute (𝕊).nondeg (split4GL2_mem_glLie_iff.1 split4HI_mem_glLie).1.1 hZ1.1 ?_
  obtain ⟨hw0, hw2, hw1, hw3⟩ := split4_wt_entries hZ1
  have hHI_eval : ∀ v : Fin 4 → F,
      adV (𝕊).QW (split4HIW (F := F)) v = ![v 0, -(v 1), v 2, -(v 3)] := fun v => by
    have hs := ((Pi.basisFun F (Fin 4)).sum_repr v).symm
    conv_lhs => rw [hs]
    rw [Fin.sum_univ_four, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      split4HIW_adV 0, split4HIW_adV 1, split4HIW_adV 2, split4HIW_adV 3]
    funext k
    simp only [Pi.basisFun_repr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Matrix.cons_val]
    match k with
    | 0 => simp [b4]
    | 1 => simp [b4]
    | 2 => simp [b4]
    | 3 => simp [b4]
  refine (Pi.basisFun F (Fin 4)).ext fun j => funext fun i => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, split4HIW_adV j, hHI_eval]
  match j with
  | 0 =>
    change (![adV (𝕊).QW Z.1 (b4 0) 0, -(adV (𝕊).QW Z.1 (b4 0) 1),
      adV (𝕊).QW Z.1 (b4 0) 2, -(adV (𝕊).QW Z.1 (b4 0) 3)] : Fin 4 → F) i = adV (𝕊).QW Z.1 (b4 0) i
    match i with
    | 0 => rfl
    | 1 => change -(adV (𝕊).QW Z.1 (b4 0) 1) = _; rw [hw0.1, neg_zero]
    | 2 => rfl
    | 3 => change -(adV (𝕊).QW Z.1 (b4 0) 3) = _; rw [hw0.2, neg_zero]
  | 1 =>
    change (![adV (𝕊).QW Z.1 (b4 1) 0, -(adV (𝕊).QW Z.1 (b4 1) 1),
      adV (𝕊).QW Z.1 (b4 1) 2, -(adV (𝕊).QW Z.1 (b4 1) 3)] : Fin 4 → F) i =
        adV (𝕊).QW Z.1 (-(b4 1)) i
    rw [map_neg, Pi.neg_apply]
    match i with
    | 0 => change adV (𝕊).QW Z.1 (b4 1) 0 = -(adV (𝕊).QW Z.1 (b4 1) 0); rw [hw1.1, neg_zero]
    | 1 => rfl
    | 2 => change adV (𝕊).QW Z.1 (b4 1) 2 = -(adV (𝕊).QW Z.1 (b4 1) 2); rw [hw1.2, neg_zero]
    | 3 => rfl
  | 2 =>
    change (![adV (𝕊).QW Z.1 (b4 2) 0, -(adV (𝕊).QW Z.1 (b4 2) 1),
      adV (𝕊).QW Z.1 (b4 2) 2, -(adV (𝕊).QW Z.1 (b4 2) 3)] : Fin 4 → F) i = adV (𝕊).QW Z.1 (b4 2) i
    match i with
    | 0 => rfl
    | 1 => change -(adV (𝕊).QW Z.1 (b4 2) 1) = _; rw [hw2.1, neg_zero]
    | 2 => rfl
    | 3 => change -(adV (𝕊).QW Z.1 (b4 2) 3) = _; rw [hw2.2, neg_zero]
  | 3 =>
    change (![adV (𝕊).QW Z.1 (b4 3) 0, -(adV (𝕊).QW Z.1 (b4 3) 1),
      adV (𝕊).QW Z.1 (b4 3) 2, -(adV (𝕊).QW Z.1 (b4 3) 3)] : Fin 4 → F) i =
        adV (𝕊).QW Z.1 (-(b4 3)) i
    rw [map_neg, Pi.neg_apply]
    match i with
    | 0 => change adV (𝕊).QW Z.1 (b4 3) 0 = -(adV (𝕊).QW Z.1 (b4 3) 0); rw [hw3.1, neg_zero]
    | 1 => rfl
    | 2 => change adV (𝕊).QW Z.1 (b4 3) 2 = -(adV (𝕊).QW Z.1 (b4 3) 2); rw [hw3.2, neg_zero]
    | 3 => rfl

/-- Every `X ∈ flagLeviLie QW bW wtW` on `split4Data` has `adV X` completely determined by its
`2×2` matrix on `span {e₀, e₂}` (weights `+1`), and its centralizer with `split4N0W` has dim ≤ 3
(spanned by `1`, `split4HIW`, `split4N0W`). -/
private theorem split4_cent_N0_eq_span {Z : (𝕊).ambient}
    (hZ : Z ∈ lieCentralizer (𝕃₄).glLie (split4N0 (F := F))) :
    ∃ rW rV a b : F,
      Z = (algebraMap F _ rW + a • split4HIW + b • split4N0W, algebraMap F _ rV) := by
  obtain ⟨hZg, hZc⟩ := mem_lieCentralizer.1 hZ
  obtain ⟨hZ1, rV, hrV⟩ := split4GL2_mem_glLie_iff.1 hZg
  obtain ⟨hw0, hw2, hw1, hw3⟩ := split4_wt_entries hZ1
  obtain ⟨hp10, hp12, hp30', hp32'⟩ := split4_adV_skew_entries hZ1
  have had_comm := adV_commute_of_commute (split4GL2_mem_glLie_iff.1 split4N0_mem_glLie).1.1 hZ1.1
    (congrArg Prod.fst hZc).symm
  have hc0 := LinearMap.congr_fun had_comm (b4 0)
  have hc2 := LinearMap.congr_fun had_comm (b4 2)
  change adV (𝕊).QW split4N0W (adV (𝕊).QW Z.1 (b4 0)) =
    adV (𝕊).QW Z.1 (adV (𝕊).QW split4N0W (b4 0)) at hc0
  change adV (𝕊).QW split4N0W (adV (𝕊).QW Z.1 (b4 2)) =
    adV (𝕊).QW Z.1 (adV (𝕊).QW split4N0W (b4 2)) at hc2
  rw [split4N0W_adV 0, Matrix.cons_val_zero, map_zero] at hc0
  rw [split4N0W_adV 2, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hc2
  have hN0_eval : ∀ v : Fin 4 → F, adV (𝕊).QW split4N0W v = v 2 • b4 0 - v 1 • b4 3 := by
    intro v
    have hs := ((Pi.basisFun F (Fin 4)).sum_repr v).symm
    conv_lhs => rw [hs]
    rw [Fin.sum_univ_four, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      split4N0W_adV 0, split4N0W_adV 1, split4N0W_adV 2, split4N0W_adV 3]
    simp only [Pi.basisFun_repr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val, smul_zero, smul_neg, zero_add, add_zero,
      sub_eq_add_neg, add_comm]
  rw [hN0_eval] at hc0 hc2
  have hb00 : b4 (F := F) 0 0 = 1 := by simp [b4]
  have hb30 : b4 (F := F) 3 0 = 0 := by simp [b4]
  have hz02 : adV (𝕊).QW Z.1 (b4 0) 2 = 0 := by
    have := congrFun hc0 0
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hb00, hb30,
      mul_one, mul_zero, sub_zero] at this
    exact this
  have hdiag : adV (𝕊).QW Z.1 (b4 2) 2 = adV (𝕊).QW Z.1 (b4 0) 0 := by
    have := congrFun hc2 0
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hb00, hb30,
      mul_one, mul_zero, sub_zero] at this
    exact this
  set a := adV (𝕊).QW Z.1 (b4 0) 0
  set b := adV (𝕊).QW Z.1 (b4 2) 0
  have hp30 : adV (𝕊).QW Z.1 (b4 3) 1 = 0 := by rw [hp30', hz02, neg_zero]
  have hp32 : adV (𝕊).QW Z.1 (b4 3) 3 = -a := by rw [hp32', hdiag]
  have had_eq : adV (𝕊).QW (Z.1 - (a • split4HIW + b • split4N0W)) = 0 := by
    refine (Pi.basisFun F (Fin 4)).ext fun j => funext fun i => ?_
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, sub_eq_zero]
    change adV (𝕊).QW Z.1 (b4 j) i =
      a * adV (𝕊).QW split4HIW (b4 j) i + b * adV (𝕊).QW split4N0W (b4 j) i
    match j with
    | 0 =>
      rw [split4HIW_adV 0, split4N0W_adV 0]
      match i with
      | 0 => simp [a, b4]
      | 1 => rw [hw0.1]; simp [b4]
      | 2 => rw [hz02]; simp [b4]
      | 3 => rw [hw0.2]; simp [b4]
    | 1 =>
      rw [split4HIW_adV 1, split4N0W_adV 1]
      match i with
      | 0 => rw [hw1.1]; simp [b4]
      | 1 => rw [hp10]; simp [a, b4]
      | 2 => rw [hw1.2]; simp [b4]
      | 3 => rw [hp12]; simp [b, b4]
    | 2 =>
      rw [split4HIW_adV 2, split4N0W_adV 2]
      match i with
      | 0 => simp [b, b4]
      | 1 => rw [hw2.1]; simp [b4]
      | 2 => rw [hdiag]; simp [a, b4]
      | 3 => rw [hw2.2]; simp [b4]
    | 3 =>
      rw [split4HIW_adV 3, split4N0W_adV 3]
      match i with
      | 0 => rw [hw3.1]; simp [b4]
      | 1 => rw [hp30]; simp [b4]
      | 2 => rw [hw3.2]; simp [b4]
      | 3 => rw [hp32]; simp [a, b4]
  have hmem_sub : Z.1 - (a • split4HIW + b • split4N0W) ∈ gspin (𝕊).QW :=
    sub_mem hZ1.1 (add_mem ((gspin _).smul_mem _ (split4GL2_mem_glLie_iff.1 split4HI_mem_glLie).1.1)
      ((gspin _).smul_mem _ (split4GL2_mem_glLie_iff.1 split4N0_mem_glLie).1.1))
  obtain ⟨rW, hrW⟩ := eq_algebraMap_of_adV_eq_zero (𝕊).nondeg hmem_sub had_eq
  exact ⟨rW, rV, a, b, Prod.ext ((eq_add_of_sub_eq hrW).trans (add_assoc _ _ _).symm) hrV⟩

/-- The orbit of `split4N0` in `(𝕃₄).glLie` is nonzero and regular (`∈ NilReg`). -/
theorem split4GL2_exists_regNil_ne_zero :
    ∃ O : NilOrbit (grpCentralizer (𝕃₄).glPart (1 : ↥(𝕃₄).glPart))
        (lieCentralizer (𝕃₄).glLie (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient)),
      O ≠ zeroOrbit _ _ ∧ O ∈ NilReg _ _ := by
  have hN0_c : split4N0 (F := F) ∈ lieCentralizer (𝕃₄).glLie
      (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient) :=
    mem_lieCentralizer.2 ⟨split4N0_mem_glLie, by simp⟩
  let O : NilOrbit (grpCentralizer (𝕃₄).glPart (1 : ↥(𝕃₄).glPart))
      (lieCentralizer (𝕃₄).glLie (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient)) :=
    Quotient.mk (nilSetoid _ _) ⟨split4N0, hN0_c, split4N0_isNilpotent⟩
  have hOne : O ≠ zeroOrbit _ _ := fun heq => by
    obtain ⟨g, -, hg⟩ := Quotient.exact heq
    have h0 : split4N0 (F := F) = 0 := by
      have := congrArg (fun z => ((g⁻¹ : (𝕊).ambientˣ) : (𝕊).ambient) * z * (g : (𝕊).ambient)) hg
      simpa [mul_assoc] using this
    exact split4N0_ne_zero h0
  refine ⟨O, hOne, ?_⟩
  refine (mk_mem_nilReg_iff (fun g hg X hX =>
    conj_mem_lieCentralizer (fun k hk _ hY => (𝕃₄).conj_mem_glLie hk hY) hg hX)
    ⟨split4N0, hN0_c, split4N0_isNilpotent⟩).2 ⟨hN0_c, split4N0_isNilpotent, ?_⟩
  -- Every `Z ∈ 𝔠_1` has `finrank (lieCentralizer 𝔠_1 Z) ≥ 4`, while `finrank (lieCentralizer 𝔠_1 N₀) ≤ 4`.
  have hge4 : ∀ Z ∈ lieCentralizer (𝕃₄).glLie (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient),
      4 ≤ finrank F ↥(lieCentralizer (lieCentralizer (𝕃₄).glLie
        (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient)) Z) := by
    intro Z hZ
    let 𝔠₁ := lieCentralizer (𝕃₄).glLie (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient)
    have hZg : Z ∈ (𝕃₄).glLie := (mem_lieCentralizer.1 hZ).1
    have h10 : ((1, 0) : (𝕊).ambient) ∈ lieCentralizer 𝔠₁ Z :=
      mem_lieCentralizer.2 ⟨mem_lieCentralizer.2 ⟨(𝕃₄).scalar_mem_glLie 1 0, by simp⟩,
        Prod.ext (by simp) (by simp)⟩
    have h01 : ((0, 1) : (𝕊).ambient) ∈ lieCentralizer 𝔠₁ Z :=
      mem_lieCentralizer.2 ⟨mem_lieCentralizer.2 ⟨(𝕃₄).scalar_mem_glLie 0 1, by simp⟩,
        Prod.ext (by simp) (by simp)⟩
    have hHI : ((split4HIW (F := F), 0) : (𝕊).ambient) ∈ lieCentralizer 𝔠₁ Z :=
      mem_lieCentralizer.2 ⟨mem_lieCentralizer.2 ⟨split4HI_mem_glLie, by simp⟩,
        (split4HI_comm hZg).symm⟩
    -- Helper: if `adV v.1` is not a scalar multiple of `adV split4HIW`, then `(1,0),(0,1),(HI,0),v` are LI.
    have hli : ∀ v : (𝕊).ambient,
        v ∈ lieCentralizer 𝔠₁ Z →
        (∀ c : F, adV (𝕊).QW v.1 ≠ c • adV (𝕊).QW split4HIW) →
        LinearIndependent F ![((1, 0) : (𝕊).ambient), (0, 1), (split4HIW, 0), v] := by
      intro v _ hv
      rw [Fintype.linearIndependent_iff]
      intro k hk
      have h1 := congrArg Prod.fst hk
      have h2 := congrArg Prod.snd hk
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero, zero_add, Prod.fst_zero, Prod.snd_zero]
        at h1 h2
      have had := congrArg (adV (𝕊).QW) h1
      simp only [map_add, map_smul, show (1 : CliffordAlgebra (𝕊).QW) = algebraMap F _ 1 from rfl,
        adV_algebraMap, smul_zero, zero_add, map_zero] at had
      have hk3 : k 3 = 0 := by
        by_contra hk3
        apply hv (-(k 2 / k 3))
        have h' : k 3 • adV (𝕊).QW v.1 = -(k 2 • adV (𝕊).QW split4HIW) :=
          eq_neg_of_add_eq_zero_right had
        have := congrArg ((k 3)⁻¹ • ·) h'
        simp only [smul_smul, inv_mul_cancel₀ hk3, one_smul, smul_neg] at this
        simpa [div_eq_inv_mul, neg_smul] using this
      rw [hk3, zero_smul, add_zero] at had h1 h2
      have hk2 : k 2 = 0 := by
        have h0 := LinearMap.congr_fun had (b4 0)
        rw [LinearMap.smul_apply, split4HIW_adV 0, LinearMap.zero_apply] at h0
        have := congrFun h0 0; simpa [b4] using this
      rw [hk2, zero_smul, add_zero] at h1
      have hk0 : k 0 = 0 := (smul_eq_zero.1 h1).resolve_right one_ne_zero
      have hk1 : k 1 = 0 := (smul_eq_zero.1 h2).resolve_right one_ne_zero
      intro i; fin_cases i <;> assumption
    by_cases hprop : ∃ c : F, adV (𝕊).QW Z.1 = c • adV (𝕊).QW split4HIW
    · obtain ⟨c, hc⟩ := hprop
      -- Then `Z.1 = r • 1 + c • split4HIW` commutes with `split4N0W`, so `split4N0` is in the centralizer.
      have hZ1_eq : ∃ r : F, Z.1 = algebraMap F _ r + c • split4HIW := by
        have hsub : Z.1 - c • split4HIW ∈ gspin (𝕊).QW :=
          sub_mem (split4GL2_mem_glLie_iff.1 hZg).1.1
            ((gspin _).smul_mem _ (split4GL2_mem_glLie_iff.1 split4HI_mem_glLie).1.1)
        have had0 : adV (𝕊).QW (Z.1 - c • split4HIW) = 0 := by
          rw [map_sub, map_smul, hc, sub_self]
        obtain ⟨r, hr⟩ := eq_algebraMap_of_adV_eq_zero (𝕊).nondeg hsub had0
        exact ⟨r, eq_add_of_sub_eq hr⟩
      obtain ⟨r, hr⟩ := hZ1_eq
      have hN0c : split4N0 ∈ lieCentralizer 𝔠₁ Z := by
        refine mem_lieCentralizer.2 ⟨hN0_c, Prod.ext ?_ (by simp [split4N0])⟩
        have hHI_N0 : split4HIW (F := F) * split4N0W = split4N0W * split4HIW :=
          congrArg Prod.fst (split4HI_comm split4N0_mem_glLie)
        change Z.1 * split4N0W = split4N0W * Z.1
        rw [hr, add_mul, mul_add, Algebra.commutes r, smul_mul_assoc, mul_smul_comm, hHI_N0]
      have hN0_not : ∀ c' : F, adV (𝕊).QW split4N0W ≠ c' • adV (𝕊).QW split4HIW := fun c' hc' => by
        have h2 := LinearMap.congr_fun hc' (b4 2)
        rw [split4N0W_adV 2, LinearMap.smul_apply, split4HIW_adV 2] at h2
        have := congrFun h2 0; simp [b4] at this
      have hli4 := hli split4N0 hN0c hN0_not
      have hli_sub : LinearIndependent F
          (fun i : Fin 4 => (⟨![((1, 0) : (𝕊).ambient), (0, 1), (split4HIW, 0), split4N0] i,
            by fin_cases i <;> assumption⟩ : ↥(lieCentralizer 𝔠₁ Z))) :=
        hli4.of_comp (lieCentralizer 𝔠₁ Z).toSubmodule.subtype
      change 4 ≤ finrank F ↥(lieCentralizer 𝔠₁ Z)
      simpa using hli_sub.fintype_card_le_finrank
    · push Not at hprop
      have hZc : Z ∈ lieCentralizer 𝔠₁ Z :=
        mem_lieCentralizer.2 ⟨hZ, rfl⟩
      have hli4 := hli Z hZc hprop
      have hli_sub : LinearIndependent F
          (fun i : Fin 4 => (⟨![((1, 0) : (𝕊).ambient), (0, 1), (split4HIW, 0), Z] i,
            by fin_cases i <;> assumption⟩ : ↥(lieCentralizer 𝔠₁ Z))) :=
        hli4.of_comp (lieCentralizer 𝔠₁ Z).toSubmodule.subtype
      change 4 ≤ finrank F ↥(lieCentralizer 𝔠₁ Z)
      simpa using hli_sub.fintype_card_le_finrank
  have hle4 : finrank F ↥(lieCentralizer (lieCentralizer (𝕃₄).glLie
      (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient)) (split4N0 (F := F))) ≤ 4 := by
    let φ : (Fin 4 → F) →ₗ[F] (𝕊).ambient :=
      { toFun := fun k =>
          (algebraMap F _ (k 0) + k 2 • split4HIW + k 3 • split4N0W, algebraMap F _ (k 1))
        map_add' := fun a b => Prod.ext (by simp [add_smul]; abel) (by simp)
        map_smul' := fun s a => Prod.ext
          (by simp [Algebra.algebraMap_eq_smul_one, smul_add, smul_smul])
          (by simp [Algebra.algebraMap_eq_smul_one, smul_smul]) }
    have hsub : (lieCentralizer (lieCentralizer (𝕃₄).glLie
        (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient)) (split4N0 (F := F))).toSubmodule ≤
        LinearMap.range φ := by
      intro Z hZ
      have hZc : Z ∈ lieCentralizer (𝕃₄).glLie (split4N0 (F := F)) :=
        mem_lieCentralizer.2 ⟨(mem_lieCentralizer.1 (mem_lieCentralizer.1 hZ).1).1,
          (mem_lieCentralizer.1 hZ).2⟩
      obtain ⟨rW, rV, a, b, hZeq⟩ := split4_cent_N0_eq_span hZc
      exact ⟨![rW, rV, a, b], hZeq.symm⟩
    calc finrank F ↥(lieCentralizer (lieCentralizer (𝕃₄).glLie
            (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient)) (split4N0 (F := F)))
        ≤ finrank F (LinearMap.range φ) := Submodule.finrank_mono hsub
      _ ≤ finrank F (Fin 4 → F) := LinearMap.finrank_range_le φ
      _ = 4 := Module.finrank_fin_fun F
  have heq4 : finrank F ↥(lieCentralizer (lieCentralizer (𝕃₄).glLie
      (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient)) (split4N0 (F := F))) = 4 :=
    le_antisymm hle4 (hge4 split4N0 hN0_c)
  let f : ↥(lieCentralizer (𝕃₄).glLie (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient)) → ℕ :=
    fun Z => finrank F ↥(lieCentralizer (lieCentralizer (𝕃₄).glLie
      (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient)) (Z : (𝕊).ambient))
  have hrank4 : (⨅ Z, f Z) = 4 :=
    le_antisymm ((InducedOrbitCheck.nat_iInf_le f ⟨split4N0, hN0_c⟩).trans_eq heq4)
      (le_ciInf fun Z => hge4 Z.1 Z.2)
  exact heq4.trans hrank4.symm

/-- Discriminant of the `2×2` matrix of `adV Y.1` on the `+1` weight space `span{e₀, e₂}`. -/
private def split4GL2_disc (Y : (𝕊).ambient) : F :=
  (adV (𝕊).QW Y.1 (b4 0) 0 - adV (𝕊).QW Y.1 (b4 2) 2) ^ 2 +
    4 * adV (𝕊).QW Y.1 (b4 2) 0 * adV (𝕊).QW Y.1 (b4 0) 2

/-- Trace-free part `M0 = adV Y.1 - tr/2 • adV HI` on `split4Data`. -/
private def split4GL2_M0 (Y : (𝕊).ambient) : Module.End F (Fin (𝕊).m → F) :=
  adV (𝕊).QW Y.1 - ((adV (𝕊).QW Y.1 (b4 0) 0 + adV (𝕊).QW Y.1 (b4 2) 2) / 2) •
    adV (𝕊).QW split4HIW

private theorem split4HI_isSS : IsSS F (adV (𝕊).QW (split4HIW (F := F))) := by
  have hHI_sq : adV (𝕊).QW (split4HIW (F := F)) * adV (𝕊).QW split4HIW = 1 := by
    refine (Pi.basisFun F (Fin 4)).ext fun j => ?_
    simp only [mul_apply_eq_comp, LinearMap.comp_apply, Module.End.one_apply]
    match j with
    | 0 =>
      have h0 : adV (𝕊).QW (split4HIW (F := F)) (b4 0) = b4 0 := split4HIW_adV 0
      rw [h0, h0]
    | 1 =>
      have h1 : adV (𝕊).QW (split4HIW (F := F)) (b4 1) = -(b4 1) := split4HIW_adV 1
      rw [h1, map_neg, h1, neg_neg]
    | 2 =>
      have h2 : adV (𝕊).QW (split4HIW (F := F)) (b4 2) = b4 2 := split4HIW_adV 2
      rw [h2, h2]
    | 3 =>
      have h3 : adV (𝕊).QW (split4HIW (F := F)) (b4 3) = -(b4 3) := split4HIW_adV 3
      rw [h3, map_neg, h3, neg_neg]
  refine isSS_of_aeval_eq_zero (p := Polynomial.X ^ 2 - 1) ?_
    (by rw [map_sub, map_pow, map_one, Polynomial.aeval_X, pow_two, hHI_sq, sub_self])
  have hsep : Polynomial.Separable ((Polynomial.X : Polynomial F) ^ 2 - Polynomial.C 1) :=
    Polynomial.separable_X_pow_sub_C 1 two_ne_zero one_ne_zero
  simpa using hsep.squarefree

private theorem split4GL2_M0_basis {Y : (𝕊).ambient} (hYg : Y ∈ (𝕃₄).glLie) :
    let a := adV (𝕊).QW Y.1 (b4 0) 0
    let b := adV (𝕊).QW Y.1 (b4 2) 0
    let c := adV (𝕊).QW Y.1 (b4 0) 2
    let d0 := adV (𝕊).QW Y.1 (b4 2) 2
    let u := (a - d0) / 2
    split4GL2_M0 Y (b4 0) = u • b4 0 + c • b4 2 ∧
    split4GL2_M0 Y (b4 1) = (-u) • b4 1 + (-b) • b4 3 ∧
    split4GL2_M0 Y (b4 2) = b • b4 0 + (-u) • b4 2 ∧
    split4GL2_M0 Y (b4 3) = (-c) • b4 1 + u • b4 3 := by
  obtain ⟨hY1, -, -⟩ := split4GL2_mem_glLie_iff.1 hYg
  obtain ⟨hw0, hw2, hw1, hw3⟩ := split4_wt_entries hY1
  obtain ⟨h11, h13, h31, h33⟩ := split4_adV_skew_entries hY1
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext k
    simp only [split4GL2_M0, LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, split4HIW_adV 0, Matrix.cons_val_zero]
    match k with
    | 0 => simp only [b4, Pi.basisFun_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2), mul_one, mul_zero, add_zero]; ring
    | 1 => rw [hw0.1]; simp [b4]
    | 2 => simp only [b4, Pi.basisFun_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0), mul_one, mul_zero, zero_add, sub_zero]
    | 3 => rw [hw0.2]; simp [b4]
  · funext k
    simp only [split4GL2_M0, LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, split4HIW_adV 1, Matrix.cons_val_one,
      Matrix.cons_val_zero, Pi.neg_apply]
    match k with
    | 0 => rw [hw1.1]; simp [b4]
    | 1 => rw [h11]; simp only [b4, Pi.basisFun_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3), mul_one, mul_zero, add_zero]; ring
    | 2 => rw [hw1.2]; simp [b4]
    | 3 => rw [h13]; simp only [b4, Pi.basisFun_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1), mul_one, mul_zero, neg_zero, zero_add, sub_zero]
  · funext k
    have h2 : adV (𝕊).QW (split4HIW (F := F)) (b4 2) = b4 2 := split4HIW_adV 2
    simp only [split4GL2_M0, LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, h2]
    match k with
    | 0 => simp only [b4, Pi.basisFun_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2), mul_one, mul_zero, add_zero, sub_zero]
    | 1 => rw [hw2.1]; simp [b4]
    | 2 => simp only [b4, Pi.basisFun_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0), mul_one, mul_zero, zero_add]; ring
    | 3 => rw [hw2.2]; simp [b4]
  · funext k
    have h3 : adV (𝕊).QW (split4HIW (F := F)) (b4 3) = -(b4 3) := split4HIW_adV 3
    simp only [split4GL2_M0, LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, h3, Pi.neg_apply]
    match k with
    | 0 => rw [hw3.1]; simp [b4]
    | 1 => rw [h31]; simp only [b4, Pi.basisFun_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3), mul_one, mul_zero, neg_zero, add_zero, sub_zero]
    | 2 => rw [hw3.2]; simp [b4]
    | 3 => rw [h33]; simp only [b4, Pi.basisFun_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1), mul_one, mul_zero, zero_add]; ring

private theorem split4GL2_M0_sq {Y : (𝕊).ambient} (hYg : Y ∈ (𝕃₄).glLie) :
    split4GL2_M0 Y * split4GL2_M0 Y = (split4GL2_disc Y / 4) • (1 : Module.End F (Fin (𝕊).m → F)) := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := split4GL2_M0_basis hYg
  set a := adV (𝕊).QW Y.1 (b4 0) 0
  set b := adV (𝕊).QW Y.1 (b4 2) 0
  set c := adV (𝕊).QW Y.1 (b4 0) 2
  set d0 := adV (𝕊).QW Y.1 (b4 2) 2
  have hdisc : split4GL2_disc Y = (a - d0) ^ 2 + 4 * b * c := rfl
  refine (Pi.basisFun F (Fin 4)).ext fun j => funext fun i => ?_
  simp only [mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.smul_apply, Module.End.one_apply,
    Pi.smul_apply, smul_eq_mul, hdisc]
  match j with
  | 0 =>
    rw [hb0, map_add, map_smul, map_smul, hb0, hb2]
    match i with
    | 0 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b4, Pi.basisFun_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2)]; ring
    | 1 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b4, Pi.basisFun_apply, Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0), Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2)]; ring
    | 2 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b4, Pi.basisFun_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0)]; ring
    | 3 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b4, Pi.basisFun_apply, Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0), Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2)]; ring
  | 1 =>
    rw [hb1, map_add, map_smul, map_smul, hb1, hb3]
    match i with
    | 0 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b4, Pi.basisFun_apply, Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1), Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3)]; ring
    | 1 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b4, Pi.basisFun_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3)]; ring
    | 2 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b4, Pi.basisFun_apply, Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1), Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3)]; ring
    | 3 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b4, Pi.basisFun_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1)]; ring
  | 2 =>
    rw [hb2, map_add, map_smul, map_smul, hb0, hb2]
    match i with
    | 0 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b4, Pi.basisFun_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2)]; ring
    | 1 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b4, Pi.basisFun_apply, Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0), Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2)]; ring
    | 2 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b4, Pi.basisFun_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0)]; ring
    | 3 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b4, Pi.basisFun_apply, Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0), Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2)]; ring
  | 3 =>
    rw [hb3, map_add, map_smul, map_smul, hb1, hb3]
    match i with
    | 0 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b4, Pi.basisFun_apply, Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1), Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3)]; ring
    | 1 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b4, Pi.basisFun_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3)]; ring
    | 2 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b4, Pi.basisFun_apply, Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1), Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3)]; ring
    | 3 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b4, Pi.basisFun_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1)]; ring

private theorem split4GL2_isRegularSS_mp
    {Y : ↥(lieCentralizer (𝕃₄).glLie
      (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient))}
    (hreg : IsRegularSS (lieCentralizer (𝕃₄).glLie
      (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient)) (Y : (𝕊).ambient)) :
    split4GL2_disc Y.1 ≠ 0 := by
  intro hdisc0
  have hYg : Y.1 ∈ (𝕃₄).glLie := (mem_lieCentralizer.1 Y.2).1
  obtain ⟨hY1, rV, hrV⟩ := split4GL2_mem_glLie_iff.1 hYg
  set tr2 := (adV (𝕊).QW Y.1.1 (b4 0) 0 + adV (𝕊).QW Y.1.1 (b4 2) 2) / 2
  have hcomm_YHI : Commute (adV (𝕊).QW Y.1.1) (tr2 • adV (𝕊).QW (split4HIW (F := F))) :=
    (show Commute _ _ from adV_commute_of_commute hY1.1
      (split4GL2_mem_glLie_iff.1 split4HI_mem_glLie).1.1
      (congrArg Prod.fst (split4HI_comm hYg))).smul_right tr2
  have hM0_sq0 : split4GL2_M0 Y.1 * split4GL2_M0 Y.1 = 0 := by
    rw [split4GL2_M0_sq hYg, hdisc0, zero_div, zero_smul]
  have hM0_0 : split4GL2_M0 Y.1 = 0 := by
    have hY1_ss : IsSS F Y.1.1 :=
      isSS_algHom (AlgHom.fst F (CliffordAlgebra (𝕊).QW) (CliffordAlgebra (𝕊).QV)) hreg.1
    have hY_isSS : IsSS F (adV (𝕊).QW Y.1.1) :=
      isSS_of_isSemisimple (isSemisimple_adV hY1.1 hY1_ss)
    have hM0_isSS : IsSS F (split4GL2_M0 Y.1) :=
      isSS_sub_of_commute hcomm_YHI hY_isSS (isSS_smul tr2 split4HI_isSS)
    exact eq_zero_of_isSS_of_isNilpotent hM0_isSS ⟨2, by rw [pow_two]; exact hM0_sq0⟩
  have hY_cent : ∀ Z ∈ (𝕃₄).glLie, Y.1 * Z = Z * Y.1 := by
    have hsub_ad : adV (𝕊).QW (Y.1.1 - tr2 • split4HIW) = 0 := by
      rw [map_sub, map_smul]; exact hM0_0
    obtain ⟨rW, hrW⟩ := eq_algebraMap_of_adV_eq_zero (𝕊).nondeg
      (sub_mem hY1.1 ((gspin _).smul_mem _ (split4GL2_mem_glLie_iff.1 split4HI_mem_glLie).1.1))
      hsub_ad
    intro Z hZ
    refine Prod.ext ?_ ?_
    · have hHI_Z : split4HIW (F := F) * Z.1 = Z.1 * split4HIW :=
        congrArg Prod.fst (split4HI_comm hZ)
      change Y.1.1 * Z.1 = Z.1 * Y.1.1
      rw [eq_add_of_sub_eq hrW, add_mul, mul_add, Algebra.commutes rW, smul_mul_assoc,
        mul_smul_comm, hHI_Z]
    · change Y.1.2 * Z.2 = Z.2 * Y.1.2
      rw [hrV]; exact Algebra.commutes rV _
  let N1W : CliffordAlgebra (𝕊).QW := ι (𝕊).QW (b4 2) * ι (𝕊).QW (b4 1)
  have hN1_adV : ∀ j : Fin 4, adV (𝕊).QW N1W (b4 j) = ![b4 2, 0, 0, -(b4 1)] j := fun j => by
    rw [adV_ι_mul_ι]
    change QuadraticMap.polar (split4Form (F := F)) (b4 1) (b4 j) • b4 2 -
        QuadraticMap.polar (split4Form (F := F)) (b4 2) (b4 j) • b4 1 = _
    rw [polar_split4Form, polar_split4Form]; fin_cases j <;> simp [b4]
  have hN1_mem : (N1W, (0 : CliffordAlgebra (𝕊).QV)) ∈ (𝕃₄).glLie := by
    refine split4GL2_mem_glLie_iff.2 ⟨⟨ι_mul_ι_mem_gspin _ _ _, fun w => ?_⟩, 0, (map_zero _).symm⟩
    refine (Pi.basisFun F (Fin 4)).ext fun j => ?_
    change adV (𝕊).QW N1W (wtProj (𝕃₄).bW (𝕃₄).wtW w ((𝕃₄).bW (j : (𝕃₄).ιW))) =
      wtProj (𝕃₄).bW (𝕃₄).wtW w (adV (𝕊).QW N1W (b4 j))
    rw [wtProj_basis (b := (𝕃₄).bW) (wt := (𝕃₄).wtW) w (j : (𝕃₄).ιW)]
    match j with
    | 0 =>
      have h0 : adV (𝕊).QW N1W (b4 0) = b4 2 := hN1_adV 0
      rw [h0]; dsimp only [split4GL2Levi]; rw [wtProj_basis]
      change adV (𝕊).QW N1W (if (1 : ℤ) = w then b4 0 else 0) = if (1 : ℤ) = w then b4 2 else 0
      split_ifs
      · exact h0
      · exact map_zero _
    | 1 =>
      have h1 : adV (𝕊).QW N1W (b4 1) = 0 := hN1_adV 1
      rw [h1, map_zero]
      change adV (𝕊).QW N1W (if (-1 : ℤ) = w then b4 1 else 0) = 0
      split_ifs
      · exact h1
      · exact map_zero _
    | 2 =>
      have h2 : adV (𝕊).QW N1W (b4 2) = 0 := hN1_adV 2
      rw [h2, map_zero]
      change adV (𝕊).QW N1W (if (1 : ℤ) = w then b4 2 else 0) = 0
      split_ifs
      · exact h2
      · exact map_zero _
    | 3 =>
      have h3 : adV (𝕊).QW N1W (b4 3) = -(b4 1) := hN1_adV 3
      rw [h3, map_neg]; dsimp only [split4GL2Levi]; rw [wtProj_basis]
      change adV (𝕊).QW N1W (if (-1 : ℤ) = w then b4 3 else 0) = -(if (-1 : ℤ) = w then b4 1 else 0)
      split_ifs
      · exact h3
      · simp
  have hab := isLieAbelian_iff_forall_commute.1 hreg.2
  have hcomm_N : split4N0 (F := F) * (N1W, 0) = (N1W, 0) * split4N0 :=
    hab split4N0 (mem_lieCentralizer.2 ⟨mem_lieCentralizer.2 ⟨split4N0_mem_glLie, by simp⟩,
        hY_cent _ split4N0_mem_glLie⟩)
      (N1W, 0) (mem_lieCentralizer.2 ⟨mem_lieCentralizer.2 ⟨hN1_mem, by simp⟩,
        hY_cent _ hN1_mem⟩)
  have had_N := adV_commute_of_commute (split4GL2_mem_glLie_iff.1 split4N0_mem_glLie).1.1
    (split4GL2_mem_glLie_iff.1 hN1_mem).1.1 (congrArg Prod.fst hcomm_N).symm
  have h0 := LinearMap.congr_fun had_N (b4 0)
  change adV (𝕊).QW split4N0W (adV (𝕊).QW N1W (b4 0)) =
    adV (𝕊).QW N1W (adV (𝕊).QW split4N0W (b4 0)) at h0
  rw [hN1_adV 0, Matrix.cons_val_zero, split4N0W_adV 0, Matrix.cons_val_zero, map_zero,
    split4N0W_adV 2] at h0
  exact (one_ne_zero : (1 : F) ≠ 0) (by simpa [b4] using congrFun h0 0)

private theorem split4GL2_isRegularSS_mpr
    {Y : ↥(lieCentralizer (𝕃₄).glLie
      (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient))}
    (hdisc_ne : split4GL2_disc Y.1 ≠ 0) :
    IsRegularSS (lieCentralizer (𝕃₄).glLie
      (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient)) (Y : (𝕊).ambient) := by
  have hYg : Y.1 ∈ (𝕃₄).glLie := (mem_lieCentralizer.1 Y.2).1
  obtain ⟨hY1, rV, hrV⟩ := split4GL2_mem_glLie_iff.1 hYg
  set a := adV (𝕊).QW Y.1.1 (b4 0) 0
  set b := adV (𝕊).QW Y.1.1 (b4 2) 0
  set c := adV (𝕊).QW Y.1.1 (b4 0) 2
  set d0 := adV (𝕊).QW Y.1.1 (b4 2) 2
  set tr2 := (a + d0) / 2
  set u := (a - d0) / 2
  have hcomm_YHI : Commute (adV (𝕊).QW Y.1.1) (tr2 • adV (𝕊).QW (split4HIW (F := F))) :=
    (show Commute _ _ from adV_commute_of_commute hY1.1
      (split4GL2_mem_glLie_iff.1 split4HI_mem_glLie).1.1
      (congrArg Prod.fst (split4HI_comm hYg))).smul_right tr2
  have hY1_ss : IsSS F Y.1.1 := by
    have hd4 : split4GL2_disc Y.1 / 4 ≠ 0 := div_ne_zero hdisc_ne (by norm_num)
    have hM0_isSS : IsSS F (split4GL2_M0 Y.1) :=
      isSS_of_aeval_eq_zero (p := Polynomial.X ^ 2 - Polynomial.C (split4GL2_disc Y.1 / 4))
        (Polynomial.separable_X_pow_sub_C (split4GL2_disc Y.1 / 4) two_ne_zero hd4).squarefree
        (by rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, pow_two,
          split4GL2_M0_sq hYg, Algebra.algebraMap_eq_smul_one, sub_self])
    have hcomm_M : Commute (split4GL2_M0 Y.1) (tr2 • adV (𝕊).QW (split4HIW (F := F))) := by
      unfold split4GL2_M0
      exact hcomm_YHI.sub_left (Commute.refl (tr2 • adV (𝕊).QW (split4HIW (F := F))))
    have had_isSS : IsSS F (adV (𝕊).QW Y.1.1) := by
      rw [show adV (𝕊).QW Y.1.1 = split4GL2_M0 Y.1 + tr2 • adV (𝕊).QW split4HIW by
        simp [split4GL2_M0, tr2, a, d0]]
      exact isSS_add_of_commute hcomm_M hM0_isSS (isSS_smul tr2 split4HI_isSS)
    exact isSS_of_isSemisimple_adV (𝕊).nondeg hY1.1 (isSemisimple_of_isSS_end had_isSS)
  obtain ⟨hM0_b0, hM0_b1, hM0_b2, hM0_b3⟩ := split4GL2_M0_basis hYg
  change split4GL2_M0 Y.1 (b4 0) = u • b4 0 + c • b4 2 at hM0_b0
  change split4GL2_M0 Y.1 (b4 1) = (-u) • b4 1 + (-b) • b4 3 at hM0_b1
  change split4GL2_M0 Y.1 (b4 2) = b • b4 0 + (-u) • b4 2 at hM0_b2
  change split4GL2_M0 Y.1 (b4 3) = (-c) • b4 1 + u • b4 3 at hM0_b3
  have hdisc_eq : split4GL2_disc Y.1 = (a - d0) ^ 2 + 4 * b * c := rfl
  refine ⟨isSS_prod hY1_ss (hrV ▸ isSS_algebraMap rV),
    isLieAbelian_iff_forall_commute.2 fun Z₁ hZ₁ Z₂ hZ₂ => ?_⟩
  have hspan_cent : ∀ Z ∈ lieCentralizer (lieCentralizer (𝕃₄).glLie
      (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient)) Y.1,
      ∃ (rW rV α β : F), Z = (algebraMap F _ rW + α • split4HIW + β • (Y.1.1 - tr2 • split4HIW),
        algebraMap F _ rV) := by
    intro Z hZ
    have hZg : Z ∈ (𝕃₄).glLie := (mem_lieCentralizer.1 (mem_lieCentralizer.1 hZ).1).1
    obtain ⟨hZ1, rVZ, hrVZ⟩ := split4GL2_mem_glLie_iff.1 hZg
    have hZc : Y.1 * Z = Z * Y.1 := (mem_lieCentralizer.1 hZ).2
    have had_c : Commute (split4GL2_M0 Y.1) (adV (𝕊).QW Z.1) := by
      have h1 := adV_commute_of_commute hZ1.1 hY1.1 (congrArg Prod.fst hZc)
      have h2 := adV_commute_of_commute hZ1.1 (split4GL2_mem_glLie_iff.1 split4HI_mem_glLie).1.1
        (congrArg Prod.fst (split4HI_comm hZg))
      exact (show Commute _ _ from h1.symm).sub_left ((show Commute _ _ from h2.symm).smul_left tr2)
    set z00 := adV (𝕊).QW Z.1 (b4 0) 0
    set z02 := adV (𝕊).QW Z.1 (b4 2) 0
    set z20 := adV (𝕊).QW Z.1 (b4 0) 2
    set z22 := adV (𝕊).QW Z.1 (b4 2) 2
    set α := (z00 + z22) / 2
    set v := (z00 - z22) / 2
    obtain ⟨hzw0, hzw2, hzw1, hzw3⟩ := split4_wt_entries hZ1
    obtain ⟨hz11, hz13, hz31, hz33⟩ := split4_adV_skew_entries hZ1
    have hZ_b0 : adV (𝕊).QW Z.1 (b4 0) = z00 • b4 0 + z20 • b4 2 := by
      funext k; match k with
      | 0 => simp [z00, b4]
      | 1 => rw [hzw0.1]; simp [b4]
      | 2 => simp [z20, b4]
      | 3 => rw [hzw0.2]; simp [b4]
    have hZ_b2 : adV (𝕊).QW Z.1 (b4 2) = z02 • b4 0 + z22 • b4 2 := by
      funext k; match k with
      | 0 => simp [z02, b4]
      | 1 => rw [hzw2.1]; simp [b4]
      | 2 => simp [z22, b4]
      | 3 => rw [hzw2.2]; simp [b4]
    have hc0 := LinearMap.congr_fun had_c.eq (b4 0)
    have hc2 := LinearMap.congr_fun had_c.eq (b4 2)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hZ_b0, hM0_b0, map_add, map_smul, map_smul,
      map_add, map_smul, map_smul, hM0_b0, hM0_b2, hZ_b0, hZ_b2] at hc0
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hZ_b2, hM0_b2, map_add, map_smul, map_smul,
      map_add, map_smul, map_smul, hM0_b0, hM0_b2, hZ_b0, hZ_b2] at hc2
    have eq1 : b * z20 = c * z02 := by
      have := congrFun hc0 0; simp [b4] at this; linear_combination this
    have eq2 : u * z20 = c * v := by
      have := congrFun hc0 2; simp [b4] at this; dsimp [v]; linear_combination -this / 2
    have eq3 : u * z02 = b * v := by
      have := congrFun hc2 0; simp [b4] at this; dsimp [v]; linear_combination this / 2
    have hden : u ^ 2 + b * c ≠ 0 := by
      intro h0; apply hdisc_ne; rw [hdisc_eq]; dsimp [u] at h0; linear_combination 4 * h0
    set β := (u * v + b * z20) / (u ^ 2 + b * c)
    have hβu : β * u = v := by
      rw [div_mul_eq_mul_div, div_eq_iff hden]; linear_combination b * eq2
    have hβb : β * b = z02 := by
      rw [div_mul_eq_mul_div, div_eq_iff hden]; linear_combination -u * eq3 + b * eq1
    have hβc : β * c = z20 := by
      rw [div_mul_eq_mul_div, div_eq_iff hden]; linear_combination -u * eq2
    have had_eq : adV (𝕊).QW (Z.1 - (α • split4HIW + β • (Y.1.1 - tr2 • split4HIW))) = 0 := by
      refine (Pi.basisFun F (Fin 4)).ext fun j => funext fun i => ?_
      simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        Pi.zero_apply, sub_eq_zero]
      change adV (𝕊).QW Z.1 (b4 j) i =
        α * adV (𝕊).QW split4HIW (b4 j) i + β * split4GL2_M0 Y.1 (b4 j) i
      match j with
      | 0 =>
        have hhi0 : adV (𝕊).QW (split4HIW (F := F)) (b4 0) = b4 0 := split4HIW_adV 0
        rw [hZ_b0, hhi0, hM0_b0]
        match i with
        | 0 => simp [b4, hβu, α, v]; ring
        | 1 => simp [b4]
        | 2 => simp [b4, hβc]
        | 3 => simp [b4]
      | 1 =>
        have hhi1 : adV (𝕊).QW (split4HIW (F := F)) (b4 1) = -(b4 1) := split4HIW_adV 1
        rw [hhi1, hM0_b1]
        match i with
        | 0 => rw [hzw1.1]; simp [b4]
        | 1 => rw [hz11]; change -z00 = _; simp [b4, hβu, α, v]; ring
        | 2 => rw [hzw1.2]; simp [b4]
        | 3 => rw [hz13]; change -z02 = _; simp [b4, hβb]
      | 2 =>
        have hhi2 : adV (𝕊).QW (split4HIW (F := F)) (b4 2) = b4 2 := split4HIW_adV 2
        rw [hZ_b2, hhi2, hM0_b2]
        match i with
        | 0 => simp [b4, hβb]
        | 1 => simp [b4]
        | 2 => simp [b4, hβu, α, v]; ring
        | 3 => simp [b4]
      | 3 =>
        have hhi3 : adV (𝕊).QW (split4HIW (F := F)) (b4 3) = -(b4 3) := split4HIW_adV 3
        rw [hhi3, hM0_b3]
        match i with
        | 0 => rw [hzw3.1]; simp [b4]
        | 1 => rw [hz31]; change -z20 = _; simp [b4, hβc]
        | 2 => rw [hzw3.2]; simp [b4]
        | 3 => rw [hz33]; change -z22 = _; simp [b4, hβu, α, v]; ring
    have hsub_mem : Z.1 - (α • split4HIW + β • (Y.1.1 - tr2 • split4HIW)) ∈ gspin (𝕊).QW :=
      sub_mem hZ1.1 (add_mem ((gspin _).smul_mem _ (split4GL2_mem_glLie_iff.1 split4HI_mem_glLie).1.1)
        ((gspin _).smul_mem _ (sub_mem hY1.1
          ((gspin _).smul_mem _ (split4GL2_mem_glLie_iff.1 split4HI_mem_glLie).1.1))))
    obtain ⟨rW, hrW⟩ := eq_algebraMap_of_adV_eq_zero (𝕊).nondeg hsub_mem had_eq
    exact ⟨rW, rVZ, α, β, Prod.ext ((eq_add_of_sub_eq hrW).trans (add_assoc _ _ _).symm) hrVZ⟩
  obtain ⟨rW₁, rV₁, α₁, β₁, rfl⟩ := hspan_cent Z₁ hZ₁
  obtain ⟨rW₂, rV₂, α₂, β₂, rfl⟩ := hspan_cent Z₂ hZ₂
  have hHI_Y : split4HIW (F := F) * Y.1.1 = Y.1.1 * split4HIW :=
    congrArg Prod.fst (split4HI_comm hYg)
  have hHI_M : Commute (split4HIW (F := F)) (Y.1.1 - tr2 • split4HIW) :=
    (show Commute _ _ from hHI_Y).sub_right ((Commute.refl _).smul_right tr2)
  refine Prod.ext ?_ (Algebra.commutes rV₁ _)
  have c1 : ∀ a b : F, Commute (algebraMap F (CliffordAlgebra (𝕊).QW) a)
      (algebraMap F (CliffordAlgebra (𝕊).QW) b) := fun a b => Algebra.commutes a _
  have c2 : ∀ a : F, Commute (algebraMap F (CliffordAlgebra (𝕊).QW) a) split4HIW :=
    fun a => Algebra.commutes a _
  have c3 : ∀ a : F, Commute (algebraMap F (CliffordAlgebra (𝕊).QW) a)
      (Y.1.1 - tr2 • split4HIW) := fun a => Algebra.commutes a _
  exact (((c1 rW₁ rW₂).add_right ((c2 rW₁).smul_right α₂)).add_right ((c3 rW₁).smul_right β₂)
    |>.add_left ((((c2 rW₂).symm.smul_left α₁).add_right
      (((Commute.refl _).smul_left α₁).smul_right α₂)).add_right
      ((hHI_M.smul_left α₁).smul_right β₂))
    |>.add_left ((((c3 rW₂).symm.smul_left β₁).add_right
      ((hHI_M.symm.smul_left β₁).smul_right α₂)).add_right
      (((Commute.refl _).smul_left β₁).smul_right β₂))).eq

/-- Helper: `𝔤_reg` on `(𝕃₄).glLie` is open: it is `{X | disc(adV X.1|_{wt+1}) ≠ 0}`. -/
private theorem split4GL2_isOpen_regularSet :
    IsOpen {Y : ↥(lieCentralizer (𝕃₄).glLie
      (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient)) |
      IsRegularSS (lieCentralizer (𝕃₄).glLie
        (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient)) (Y : (𝕊).ambient)} := by
  let p00 : (𝕊).ambient →ₗ[F] F :=
    (LinearMap.proj (R := F) (0 : Fin 4)).comp
      ((LinearMap.applyₗ (b4 (F := F) 0)).comp ((adV (𝕊).QW).comp (LinearMap.fst F _ _)))
  let p02 : (𝕊).ambient →ₗ[F] F :=
    (LinearMap.proj (R := F) (0 : Fin 4)).comp
      ((LinearMap.applyₗ (b4 (F := F) 2)).comp ((adV (𝕊).QW).comp (LinearMap.fst F _ _)))
  let p20 : (𝕊).ambient →ₗ[F] F :=
    (LinearMap.proj (R := F) (2 : Fin 4)).comp
      ((LinearMap.applyₗ (b4 (F := F) 0)).comp ((adV (𝕊).QW).comp (LinearMap.fst F _ _)))
  let p22 : (𝕊).ambient →ₗ[F] F :=
    (LinearMap.proj (R := F) (2 : Fin 4)).comp
      ((LinearMap.applyₗ (b4 (F := F) 2)).comp ((adV (𝕊).QW).comp (LinearMap.fst F _ _)))
  have hdisc_cont : Continuous (fun Y : ↥(lieCentralizer (𝕃₄).glLie
      (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient)) => split4GL2_disc Y.1) := by
    have c00 : Continuous p00 := IsModuleTopology.continuous_of_linearMap p00
    have c02 : Continuous p02 := IsModuleTopology.continuous_of_linearMap p02
    have c20 : Continuous p20 := IsModuleTopology.continuous_of_linearMap p20
    have c22 : Continuous p22 := IsModuleTopology.continuous_of_linearMap p22
    exact (((c00.comp continuous_subtypeVal).sub (c22.comp continuous_subtypeVal)).pow 2).add
      ((continuous_const.mul (c02.comp continuous_subtypeVal)).mul
        (c20.comp continuous_subtypeVal))
  have hset : {Y : ↥(lieCentralizer (𝕃₄).glLie
      (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient)) |
      IsRegularSS (lieCentralizer (𝕃₄).glLie
        (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient)) (Y : (𝕊).ambient)} =
      (fun Y => split4GL2_disc Y.1) ⁻¹' ({0}ᶜ) := by
    ext Y
    exact ⟨split4GL2_isRegularSS_mp, split4GL2_isRegularSS_mpr⟩
  rw [hset]
  exact isClosed_singleton.isOpen_compl.preimage hdisc_cont

open Classical in
/-- **(V) Sharpness of `IsTempered` on a `GL₂`-step (axiom-free)**: for `split4GL2Levi`, the
trivial representation is irreducible unitary with continuous character `1` and local expansion
`Pi.single (zeroOrbit _ _) 1` at `1`, whose coefficient at the nonzero regular nilpotent orbit
`O_reg` is `0 ≠ 1`. -/
theorem check_gl2_step_trivial_germ_zero (ψ : NontrivialAddChar F) :
    ∃ (O : NilOrbit (grpCentralizer (𝕃₄).glPart (1 : ↥(𝕃₄).glPart))
        (lieCentralizer (𝕃₄).glLie (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient)))
      (c : NilOrbit (grpCentralizer (𝕃₄).glPart (1 : ↥(𝕃₄).glPart))
        (lieCentralizer (𝕃₄).glLie (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient)) → ℂ),
      O ∈ NilReg _ _ ∧
      (trivialRep ↥(𝕃₄).glPart).IsIrreducible ∧
      IsCharacterOf (trivialRep ↥(𝕃₄).glPart) (fun _ => 1) ∧
      ContinuousOn (fun _ : ↥(𝕃₄).glPart => (1 : ℂ)) (regularSet (𝕃₄).glPart (𝕃₄).glLie) ∧
      HasGermExpansion (𝕃₄).glPart (𝕃₄).glLie (𝕊).bilin ψ (fun _ => 1) 1 c ∧
      c O = 0 := by
  haveI := subgroup_t2Space F (𝕊).ambient (𝕃₄).glPart
  haveI := totallyDisconnectedSpace_subgroup F (𝕊).ambient (𝕃₄).glPart
  obtain ⟨O, hOne, hOreg⟩ := split4GL2_exists_regNil_ne_zero (F := F)
  have hlie1 : lieCentralizer (𝕃₄).glLie (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient) =
      (𝕃₄).glLie := lieCentralizer_one (𝕃₄).glLie
  have hnd1 : (restrictForm (lieCentralizer (𝕃₄).glLie
      (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient)) (𝕊).bilin).Nondegenerate := by
    rw [hlie1]; exact split4GL2_hnd
  have hopen_gl := split4GL2_isOpen_regularSet (F := F)
  let O₀ := zeroOrbit (F := F) (grpCentralizer (𝕃₄).glPart (1 : ↥(𝕃₄).glPart))
    (lieCentralizer (𝕃₄).glLie (((1 : ↥(𝕃₄).glPart) : (𝕊).ambientˣ) : (𝕊).ambient))
  have hexp : HasGermExpansion (𝕃₄).glPart (𝕃₄).glLie (𝕊).bilin ψ (fun _ => 1) 1
      (Pi.single O₀ 1) := by
    refine ⟨(Set.finite_singleton O₀).subset fun O' hO' => by
      by_contra h; exact hO' (Pi.single_eq_of_ne h _), Set.univ, Filter.univ_mem,
      fun X _ hXc hXr _ _ => ?_⟩
    rw [finsum_eq_single _ O₀ (fun O' hO' => by rw [Pi.single_eq_of_ne hO', zero_mul]),
      Pi.single_eq_same, one_mul]
    exact (jHat_zeroOrbit_eq_one_of_isRegularSS_of_isOpen _ _ _ ψ hnd1 hopen_gl hXc hXr).symm
  exact ⟨O, Pi.single O₀ 1, hOreg, trivialRep_isIrreducible _, isCharacterOf_trivialRep,
    continuousOn_const, hexp, Pi.single_eq_of_ne hOne _⟩

/-- **(C) `IsTempered` cannot be weakened to `ρ.IsIrreducible`**: under `rodier_germ_one_glPart`,
the trivial representation of `split4GL2Levi.glPart` is not tempered. -/
theorem check_gl2_step_not_isTempered (F : Type) [NontriviallyNormedField F] [PAdicField F] :
    ¬ IsTempered (trivialRep ↥((split4GL2Levi (F := F)).glPart)) := by
  intro htemp
  obtain ⟨ψ⟩ := nonempty_nontrivialAddChar (F := F)
  obtain ⟨O, c, hOreg, -, hch, hcont, hexp, hc0⟩ := check_gl2_step_trivial_germ_zero (F := F) ψ
  have hc1 := rodier_germ_one_glPart (split4Data (F := F)) ψ (split4GL2Levi (F := F)) split4GL2_hnd
    (trivialRep ↥((split4GL2Levi (F := F)).glPart)) htemp (fun _ => 1) hch hcont c hexp O hOreg
  rw [hc0] at hc1
  exact zero_ne_one hc1

end GL2StepSharpness

/-! ## 6. Live automation probes -/

set_option maxHeartbeats 400000 in
-- Live `grind`/`simp_all` probe at `toyD` over `ℚ_[2]` needs extra heartbeats.
/-- **Live automation probe on `rodier_germ_one_glPart`** at `toyD` over `ℚ_[2]` (residue
characteristic `2`, non-compact centre): `grind` and `simp_all` do not derive `False`. -/
theorem automation_probe_rodier_toyD (ψ : NontrivialAddChar ℚ_[2]) : True := by
  obtain ⟨L, hnd, ρ, htemp, θ, hch, hcont, c, hexp, O, hOreg, -⟩ := check_toyD_q2 ψ
  have h1 := rodier_germ_one_glPart (toyD (F := ℚ_[2])) ψ L hnd ρ htemp θ hch hcont c hexp O hOreg
  fail_if_success (exfalso; grind)
  fail_if_success (exfalso; simp_all; done)
  trivial

set_option maxHeartbeats 400000 in
-- Live `grind`/`simp_all` probe on `gl2Data` / `gl2Levi` needs extra heartbeats.
/-- **Live automation probe on `rodier_germ_one_glPart`** on the proper torus Levi
`gl2Data` / `gl2Levi`: `grind` and `simp_all` do not derive `False`. -/
theorem automation_probe_rodier_gl2Levi (ψ : NontrivialAddChar F) : True := by
  let d := GGPData.gl2Data (F := F)
  let L := InducedCharacterCheck.gl2Flag (F := F)
  haveI := subgroup_t2Space F d.ambient L.glPart
  haveI := totallyDisconnectedSpace_subgroup F d.ambient L.glPart
  haveI := subgroup_locallyCompactSpace_of_isClosed F d.ambient L.glPart L.isClosed_glPart
  have hcomm : ∀ a b : ↥L.glPart, a * b = b * a := fun a b =>
    Subtype.ext (congrArg (fun m : ↥L.Mamb => (m : d.ambientˣ))
      (InducedCharacterCheck.gl2_Mamb_comm ⟨a.1, L.glPart_le a.2⟩ ⟨b.1, L.glPart_le b.2⟩))
  have htemp : IsTempered (trivialRep ↥L.glPart) :=
    ⟨trivialRep_isIrreducible _,
      weaklyContainedIn_leftRegular_of_isClosed_comm F L.glPart L.isClosed_glPart hcomm _
        (trivialRep_ρ_apply _)⟩
  have h1 : ∀ (c : NilOrbit (grpCentralizer L.glPart (1 : ↥L.glPart))
      (lieCentralizer L.glLie (((1 : ↥L.glPart) : d.ambientˣ) : d.ambient)) → ℂ),
      HasGermExpansion L.glPart L.glLie d.bilin ψ (fun _ => 1) 1 c →
      ∀ O ∈ NilReg _ _, c O = 1 := fun c hc O hO =>
    rodier_germ_one_glPart d ψ L gl2Levi_hnd (trivialRep ↥L.glPart) htemp
      (fun _ => 1) isCharacterOf_trivialRep continuousOn_const c hc O hO
  fail_if_success (exfalso; grind)
  fail_if_success (exfalso; simp_all; done)
  trivial

end GSpinGGP.AxiomRedTeam.RodierGLPartCheck
