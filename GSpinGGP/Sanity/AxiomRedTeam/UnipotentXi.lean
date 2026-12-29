/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.GLLiftModulus
import GSpinGGP.Literature.UnipotentXi

/-!
# Checks of `bp_unipotent_xi_integrable` and of `IsNondegAddChar`

* (V) `unipotentXi_check_trivial`: for an empty second flag, i.e. `P = G`, `N = 1`, the conclusion
  holds; proved without the axiom.  `unipotentXi_check_anisotropic`: for `Q` anisotropic the
  hypotheses hold with `φ = 0`, and so does the conclusion; proved without the axiom.
* (V) `unipotentXi_check_plane`: for a hyperbolic plane, where `GSpin(V)` is a torus, the hypotheses
  hold with `φ = 0` (`isNondegAddChar_zero_of_plane`) for a flag of length `1`, and so does the
  conclusion, because `N = 1` (`eq_one_of_mem_flagUnip_plane`); proved without the axiom.
* `not_isNondegAddChar_zero`: `φ = 0` is excluded as soon as there is a proper parabolic subgroup
  containing the stabilizer of the flag (for `dim V = 3` isotropic, say).  Otherwise the axiom would
  claim the convergence of `∫_N Ξ e^{εσ}`.
* `not_isNondegAddChar_splitFour`: for `W = 0` and `n = 2` (type `D₂ = A₁ × A₁`) the character
  `b(f₁, n e₀)`, nontrivial on only one of the two simple root spaces, is excluded; with the term
  `b(f₁, n f₀)` it is allowed (`isNondegAddChar_splitFour`).
* Automation: in context the axiom does not close `False`.

Not covered: the convergence itself for a nontrivial `N`.
-/

noncomputable section

open Module QuadraticMap MeasureTheory

namespace GSpinGGP.AxiomRedTeam

section Algebra

variable {K : Type*} [Field K] [Invertible (2 : K)] {V : Type*} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V}

theorem isNondegAddChar_zero_iff (Fl : IsotropicFlag Q) : IsNondegAddChar Fl 0 ↔
    ∀ Fl' : IsotropicFlag Q, flagStab Fl ≤ flagStab Fl' → flagStab Fl' = ⊤ := by
  refine ⟨fun h Fl' hle => by_contra fun hne => ?_, fun h => ⟨fun _ _ _ _ => by simp,
    fun Fl' hle hne => absurd (h Fl' hle) hne⟩⟩
  obtain ⟨n, -, hn⟩ := h.ne_zero Fl' hle hne
  exact hn rfl

/-- **`φ = 0` is excluded** when there is a proper parabolic subgroup. -/
theorem not_isNondegAddChar_zero {Fl Fl' : IsotropicFlag Q} (hle : flagStab Fl ≤ flagStab Fl')
    (hne : flagStab Fl' ≠ ⊤) : ¬ IsNondegAddChar Fl 0 := fun h =>
  hne ((isNondegAddChar_zero_iff Fl).1 h Fl' hle)

omit [Invertible (2 : K)] in
/-- For `Q` anisotropic every isotropic flag is empty. -/
theorem len_eq_zero_of_anisotropic (hQ : Q.Anisotropic) (Fl : IsotropicFlag Q) : Fl.len = 0 := by
  by_contra h0
  have h1 := Fl.strictMono (show (0 : Fin (Fl.len + 1)) < Fin.last _ from
    Fin.pos_iff_ne_zero.2 fun h => h0 (congrArg Fin.val h))
  rw [Fl.sub_zero] at h1
  exact h1.ne ((Submodule.eq_bot_iff _).2 fun v hv => hQ v (Fl.isotropic _ v hv)).symm

variable [FiniteDimensional K V]

/-- For an empty flag `N = 1`. -/
theorem eq_one_of_mem_flagUnip (hQ : IsNondeg Q) {Fl : IsotropicFlag Q} (h : Fl.len = 0)
    {n : GSpin Q} (hn : n ∈ flagUnip Fl) : n = 1 := by
  have htop : Fl.top = ⊥ := by
    rw [IsotropicFlag.top, show Fin.last Fl.len = 0 from Fin.ext h, Fl.sub_zero]
  refine eq_one_of_specP_eq_one hQ (LinearEquiv.ext fun v => ?_) hn.2.2.2
  have h1 := hn.2.2.1 v (LinearMap.BilinForm.mem_orthogonal_iff.2 fun z hz => by
    rw [htop, Submodule.mem_bot] at hz
    rw [hz]; exact LinearMap.map_zero₂ _ _)
  rw [htop, Submodule.mem_bot, sub_eq_zero] at h1
  exact h1

variable [CharZero K]

/-- For a hyperbolic plane `φ = 0` is non-degenerate. -/
theorem isNondegAddChar_zero_of_plane (hQ : IsNondeg Q) {e f : Fin 1 → V}
    (hF : IsHypFrame Q ⊥ e f) : IsNondegAddChar (hF.flag hQ) 0 := by
  have h := hF.isNondegAddChar_frameChar hQ (fun _ _ => Subsingleton.elim _ _)
    (c := fun _ => 1) (fun _ => one_ne_zero) (w := 0) (zero_mem _) (c' := 1)
    (Or.inr ⟨rfl, one_ne_zero⟩)
  have h0 : frameChar Q e f (fun _ => 1) 0 1 = 0 := LinearMap.ext fun A => by
    simp [frameChar_apply, succVec]
  rwa [h0] at h

/-- For a hyperbolic plane the unipotent radical of the flag of the frame is trivial. -/
theorem eq_one_of_mem_flagUnip_plane (hQ : IsNondeg Q) {e f : Fin 1 → V}
    (hF : IsHypFrame Q ⊥ e f) {n : GSpin Q} (hn : n ∈ flagUnip (hF.flag hQ)) : n = 1 := by
  have hdim : finrank K V = 2 := by have := hF.finrank_add; rw [finrank_bot] at this; omega
  obtain ⟨t, ht, ht'⟩ := exists_smul_of_isometry_det_one hdim (hF.apply_e_eq_zero 0)
    (hF.apply_f_eq_zero 0) (hF.polar_ef_self 0) (specP Q n : V →ₗ[K] V) (specP_isometry n)
    (det_specP n)
  rw [LinearEquiv.coe_toLinearMap] at ht ht'
  have he0 : e 0 ≠ 0 := fun h => by
    have := hF.polar_ef_self 0; rw [h] at this; simp at this
  -- `P(n) e₀ - e₀ ∈ Z₀ = 0`
  have h1 := hn.2.1 (⟨0, by rw [hF.flag_len]; omega⟩ : Fin (hF.flag hQ).len) (e 0) (by
    change e 0 ∈ (hF.flag hQ).sub (1 : Fin 2)
    rw [hF.flag_sub hQ]; exact Submodule.subset_span ⟨0, by simp, rfl⟩)
  rw [show (⟨0, by rw [hF.flag_len]; omega⟩ : Fin (hF.flag hQ).len).castSucc = 0 from rfl,
    (hF.flag hQ).sub_zero, Submodule.mem_bot, sub_eq_zero] at h1
  have ht1 : ((t⁻¹ : Kˣ) : K) = 1 := by
    have h2 : (((t⁻¹ : Kˣ) : K) - 1) • e 0 = 0 := by rw [sub_smul, one_smul, ← ht, h1, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right he0)
  have ht2 : (t : K) = 1 := by
    have : t⁻¹ = 1 := Units.ext ht1
    rw [inv_eq_one.1 this]; rfl
  refine eq_one_of_specP_eq_one hQ (LinearEquiv.ext fun v => ?_) hn.2.2.2
  have h := hF.proj_mem v
  rw [Submodule.mem_bot, sub_eq_zero, IsHypFrame.frameSum, Fin.sum_univ_one] at h
  rw [h, map_add, map_smul, map_smul, ht, ht', ht1, ht2, one_smul, one_smul]
  rfl

/-- For `W = 0`, `n = 2` the sum of both simple root coordinates is non-degenerate. -/
theorem isNondegAddChar_splitFour (hQ : IsNondeg Q) {e f : Fin 2 → V} (hF : IsHypFrame Q ⊥ e f) :
    IsNondegAddChar (hF.flag hQ) (frameChar Q e f (fun _ => 1) 0 1) :=
  hF.isNondegAddChar_frameChar hQ (fun _ _ => Subsingleton.elim _ _) (fun _ => one_ne_zero)
    (zero_mem _) (Or.inr ⟨rfl, one_ne_zero⟩)

omit [CharZero K] in
/-- For `W = 0`, `n = 2` one simple root coordinate alone is degenerate: it vanishes on the
unipotent radical of the stabilizer of `⟨e₀, e₁⟩`. -/
theorem not_isNondegAddChar_splitFour (hQ : IsNondeg Q) {e f : Fin 2 → V}
    (hF : IsHypFrame Q ⊥ e f) :
    ¬ IsNondegAddChar (hF.flag hQ) (frameChar Q e f (fun _ => 1) 0 0) := by
  intro h
  obtain ⟨Fl', hlen, htop, -⟩ := hF.exists_flag_splitting hQ
  have hsub : ∀ i : Fin (Fl'.len + 1), Fl'.sub i = ⊥ ∨
      Fl'.sub i = Submodule.span K (Set.range e) :=
    fun i => by
      rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
      · exact Or.inl (by rw [show i = 0 from Fin.ext hi, Fl'.sub_zero])
      · refine Or.inr (htop ▸ congrArg Fl'.sub (Fin.ext ?_))
        have := i.isLt; rw [Fin.val_last]; omega
  have hle : flagStab (hF.flag hQ) ≤ flagStab Fl' := fun g hg => by
    rw [IsHypFrame.mem_flagStab_flag_iff] at hg
    refine mem_flagStab_iff.2 fun i v hv => ?_
    rcases hsub i with hi | hi <;> rw [hi] at hv ⊢
    · rw [(Submodule.mem_bot K).1 hv, map_zero]; exact zero_mem _
    · refine Submodule.span_induction (p := fun v _ => specP Q g v ∈ _) ?_
        (by rw [map_zero]; exact zero_mem _)
        (fun x y _ _ hx hy => by rw [map_add]; exact add_mem hx hy)
        (fun c x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ _ hx) hv
      rintro _ ⟨i, rfl⟩
      exact Submodule.span_mono (Set.image_subset_range _ _) (hg i)
  -- the transvection along `f₀`, `f₁` does not preserve `⟨e₀, e₁⟩`
  have hne : flagStab Fl' ≠ ⊤ := fun htop' => by
    have hg : gspinTransvection hQ (hF.apply_f_eq_zero 0) (hF.bform_ff 0 1) ∈ flagStab Fl' :=
      htop' ▸ Subgroup.mem_top _
    have h1 := mem_flagStab_iff.1 hg (Fin.last _) (e 0) (by
      change e 0 ∈ Fl'.top; rw [htop]; exact Submodule.subset_span ⟨0, rfl⟩)
    change _ ∈ Fl'.top at h1
    have h3 := bform_eq_zero_of_isTotallyIsotropic (Fl'.isotropic (Fin.last _))
      (show e 1 ∈ Fl'.top by rw [htop]; exact Submodule.subset_span ⟨1, rfl⟩) h1
    rw [specP_gspinTransvection, hF.bform_fe, hF.bform_fe] at h3
    exact Invertible.ne_zero (2 : K) (by
      simpa [hF.bform_ee, bform_comm Q (e 1), hF.bform_fe] using h3)
  obtain ⟨n, hn, hφ⟩ := h.ne_zero Fl' hle hne
  refine hφ ?_
  -- `n` fixes `e₀`
  have he : specP Q n (e 0) - e 0 = 0 := by
    have hl : Fl'.len = 1 := by simpa using hlen
    have h1 := hn.2.1 ⟨0, by omega⟩ (e 0) (by
      rw [show (⟨0, by omega⟩ : Fin Fl'.len).succ = Fin.last _ from Fin.ext (by simp [hl])]
      change e 0 ∈ Fl'.top; rw [htop]; exact Submodule.subset_span ⟨0, rfl⟩)
    rw [show (⟨0, by omega⟩ : Fin Fl'.len).castSucc = 0 from Fin.ext rfl, Fl'.sub_zero] at h1
    exact (Submodule.mem_bot K).1 h1
  have hA : ((specP Q n : V →ₗ[K] V) - 1 : Module.End K V) (e 0) = 0 := he
  rw [frameChar_apply, Fin.sum_univ_two, hA]
  simp [succVec]

end Algebra

variable {F : Type*} [NontriviallyNormedField F] [PAdicField F]
  {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {Q : QuadraticForm F V}

/-- **(V) The conclusion for `N = 1`**, without the axiom. -/
theorem unipotentXi_check_trivial (hQ : IsNondeg Q) (I : IwasawaDecomp (GSpin Q))
    (φ : Module.End F V →ₗ[F] F) {Fl' : IsotropicFlag Q} (h : Fl'.len = 0)
    [LocallyCompactSpace (GSpin Q)] (μ : Measure ↥(flagUnip Fl')) [μ.IsHaarMeasure] (δ : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ Integrable (fun n : ↥(flagUnip Fl') =>
      I.xi (n : GSpin Q) * Real.exp (ε * logNorm F (GSpin Q) n) *
        (1 + ‖φ ((specP Q n : V →ₗ[F] V) - 1)‖) ^ (-δ)) μ := by
  have : Subsingleton ↥(flagUnip Fl') := ⟨fun a b => Subtype.ext
    ((eq_one_of_mem_flagUnip hQ h a.property).trans (eq_one_of_mem_flagUnip hQ h b.property).symm)⟩
  have : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  exact ⟨1, one_pos, Integrable.of_finite⟩

/-- **(V) `Q` anisotropic**: the hypotheses hold with `φ = 0`, and the conclusion holds, without the
axiom. -/
theorem unipotentXi_check_anisotropic (hQ : IsNondeg Q) (han : Q.Anisotropic)
    (I : IwasawaDecomp (GSpin Q)) (Fl Fl' : IsotropicFlag Q) [LocallyCompactSpace (GSpin Q)]
    (μ : Measure ↥(flagUnip Fl')) [μ.IsHaarMeasure] (δ : ℝ) :
    IsNondegAddChar Fl 0 ∧ flagStab Fl ≤ flagStab Fl' ∧
    ∃ ε : ℝ, 0 < ε ∧ Integrable (fun n : ↥(flagUnip Fl') =>
      I.xi (n : GSpin Q) * Real.exp (ε * logNorm F (GSpin Q) n) *
        (1 + ‖(0 : Module.End F V →ₗ[F] F) ((specP Q n : V →ₗ[F] V) - 1)‖) ^ (-δ)) μ := by
  have h : ∀ Fl : IsotropicFlag Q, flagStab Fl = ⊤ := fun Fl =>
    flagStab_eq_top_of_len_eq_zero _ (len_eq_zero_of_anisotropic han Fl)
  exact ⟨(isNondegAddChar_zero_iff Fl).2 fun Fl' _ => h Fl', by rw [h, h],
    unipotentXi_check_trivial hQ I 0 (len_eq_zero_of_anisotropic han Fl') μ δ⟩

/-- **(V) hyperbolic plane**: the hypotheses of the axiom hold with `φ = 0`, and the conclusion
holds; proved without the axiom. -/
theorem unipotentXi_check_plane (hQ : IsNondeg Q) {e f : Fin 1 → V} (hF : IsHypFrame Q ⊥ e f)
    (I : IwasawaDecomp (GSpin Q)) [LocallyCompactSpace (GSpin Q)]
    (μ : Measure ↥(flagUnip (hF.flag hQ))) [μ.IsHaarMeasure] (δ : ℝ) :
    IsNondegAddChar (hF.flag hQ) 0 ∧
    ∃ ε : ℝ, 0 < ε ∧ Integrable (fun n : ↥(flagUnip (hF.flag hQ)) =>
      I.xi (n : GSpin Q) * Real.exp (ε * logNorm F (GSpin Q) n) *
        (1 + ‖(0 : Module.End F V →ₗ[F] F) ((specP Q n : V →ₗ[F] V) - 1)‖) ^ (-δ)) μ := by
  have : Subsingleton ↥(flagUnip (hF.flag hQ)) := ⟨fun a b => Subtype.ext
    ((eq_one_of_mem_flagUnip_plane hQ hF a.property).trans
      (eq_one_of_mem_flagUnip_plane hQ hF b.property).symm)⟩
  have : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  exact ⟨isNondegAddChar_zero_of_plane hQ hF, 1, one_pos, Integrable.of_finite⟩

/-- Automation probe: the axiom in context does not close `False`. -/
example (hQ : IsNondeg Q) {Fl : IsotropicFlag Q} (hFl : Fl.IsFull) (I : IwasawaDecomp (GSpin Q))
    (hI : I.P = flagStab Fl) {φ : Module.End F V →ₗ[F] F} (hφ : IsNondegAddChar Fl φ)
    [LocallyCompactSpace (GSpin Q)] (μ : Measure ↥(flagUnip Fl)) [μ.IsHaarMeasure] : True := by
  have h := bp_unipotent_xi_integrable hQ hFl I hFl hI hφ le_rfl μ one_pos
  fail_if_success (exfalso; simp_all; done)
  fail_if_success (exfalso; aesop; done)
  fail_if_success (exfalso; grind)
  trivial

end GSpinGGP.AxiomRedTeam
