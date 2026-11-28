/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.GSpin

/-!
# The split grading of a semisimple isometry

Let `Q` be a nondegenerate quadratic form on a finite-dimensional space `V` over a field `K` in
which `2` is invertible, and `s` a semisimple isometry of `Q`.  Then `V` has a basis `b` with
integer weights `wt` such that (`exists_isIsometryGrading`, `IsIsometryGrading`):

* `b(bᵢ, bⱼ) = 0` unless `wtᵢ + wtⱼ = 0`, the weights lie in `[−n, n]`, every weight `1, …, n`
  occurs, and the weights sum to `0` (a weight grading of length `n`);
* every weight space `V_w` is `s`-stable;
* for `w > 0`, `V_w` is `s`-irreducible (no `s`-stable subspaces other than `0` and `V_w`);
* `V_0` contains no nonzero `s`-stable totally isotropic subspace.

So `V = ⊕_{w > 0} (V_w ⊕ V_{−w}) ⊕ V_0`, each `V_w ⊕ V_{−w}` hyperbolic with the totally
isotropic `V_w`, `V_{−w}` in duality, and `s` acting on `V_0` without isotropic stable subspaces.
This is the linear algebra behind the minimal Levi subgroup `M(x)` containing a regular
semisimple element (Beuzart-Plessis, Astérisque 418, §5.2; Waldspurger, Compos. Math. 146 (2010),
§2.3), where the split part of the centralizer torus acts by scalars on each `V_w`.

Proof (`exists_isIsometryGrading_of_le`, by induction on the dimension of an `s`-stable subspace
`N` on which the form is nondegenerate).  If `N` contains no nonzero `s`-stable totally isotropic
subspace, all weights are `0`.  Otherwise take such a subspace `A` of minimal dimension; it is
`s`-irreducible.  An `s`-stable complement `C` of `N ∩ A^⊥` in `N` (semisimplicity) pairs
perfectly with `A`; with `φ : C → A` defined by `b(φ c, c') = b(c, c')`, the space
`A' = {c − ½ φ c}` is `s`-stable, totally isotropic and in perfect duality with `A`
(`exists_isotropic_dual`).  Then `N = (A ⊕ A') ⊕ R` with `R = N ∩ (A ⊕ A')^⊥` `s`-stable and
nondegenerate; grade `R` by induction and give `A`, `A'` the weights `±(n + 1)`.
-/

noncomputable section

open Module Submodule Set

namespace GSpinGGP

variable {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]

/-- The form `b` is nondegenerate on the subspace `N`. -/
def IsNondegOn (B : LinearMap.BilinForm K V) (N : Submodule K V) : Prop :=
  ∀ x ∈ N, (∀ y ∈ N, B x y = 0) → x = 0

variable {Q : QuadraticForm K V} {s : Module.End K V}

section Basic

theorem bform_self (x : V) : bform Q x x = Q x :=
  QuadraticMap.associated_eq_self_apply K Q x

/-- An isometry of `Q` preserves `b`. -/
theorem bform_map_map (hs : ∀ v, Q (s v) = Q v) (x y : V) : bform Q (s x) (s y) = bform Q x y := by
  simp only [bform, QuadraticMap.associated_apply, ← map_add, hs]

/-- A subspace on which `b` vanishes is totally isotropic. -/
theorem isTotallyIsotropic_of_bform {A : Submodule K V}
    (h : ∀ a ∈ A, ∀ a' ∈ A, bform Q a a' = 0) : IsTotallyIsotropic Q A := fun a ha => by
  rw [← bform_self]; exact h a ha a ha

/-- An isometry of a nondegenerate form is injective. -/
theorem injective_of_isometry (hQ : (bform Q).Nondegenerate) (hs : ∀ v, Q (s v) = Q v) :
    Function.Injective s := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  refine hQ.1 v fun y => ?_
  rw [← bform_map_map hs, hv, map_zero, LinearMap.zero_apply]

variable [FiniteDimensional K V]

/-- An injective endomorphism maps each invariant subspace onto itself. -/
theorem map_eq_of_mem_invtSubmodule (hinj : Function.Injective s) {X : Submodule K V}
    (hX : X ∈ s.invtSubmodule) : X.map s = X := by
  refine Submodule.eq_of_le_of_finrank_eq ((Module.End.mem_invtSubmodule_iff_map_le _).1 hX) ?_
  exact LinearEquiv.finrank_eq (X.equivMapOfInjective s hinj).symm

theorem exists_preimage_of_mem_invtSubmodule (hinj : Function.Injective s) {X : Submodule K V}
    (hX : X ∈ s.invtSubmodule) {y : V} (hy : y ∈ X) : ∃ x ∈ X, s x = y := by
  rw [← map_eq_of_mem_invtSubmodule hinj hX] at hy
  exact hy

/-- The `b`-orthogonal of an `s`-stable subspace, inside an `s`-stable `N`, is `s`-stable. -/
theorem inf_orthogonal_mem_invtSubmodule (hinj : Function.Injective s) (hs : ∀ v, Q (s v) = Q v)
    {N X : Submodule K V} (hN : N ∈ s.invtSubmodule) (hX : X ∈ s.invtSubmodule) :
    N ⊓ (bform Q).orthogonal X ∈ s.invtSubmodule := by
  rintro v ⟨hvN, hvX⟩
  refine ⟨hN hvN, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := exists_preimage_of_mem_invtSubmodule hinj hX hy
  change bform Q (s x) (s v) = 0
  rw [bform_map_map hs]
  exact hvX x hx

end Basic

section Dual

variable [FiniteDimensional K V]

/-- **Perfect pairings**: if `a ↦ b(a, ·)|_C` is injective on `A` and `dim C ≤ dim A`, it is an
isomorphism `A ≃ C^*`. -/
def pairingEquiv {A C : Submodule K V}
    (hinj : ∀ a ∈ A, (∀ c ∈ C, bform Q a c = 0) → a = 0) (hdim : finrank K C ≤ finrank K A) :
    A ≃ₗ[K] Module.Dual K C :=
  have hi : Function.Injective (LinearMap.domRestrict₁₂ (bform Q) A C) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    exact Subtype.ext (hinj a a.2 fun c hc => congr($ha ⟨c, hc⟩))
  LinearEquiv.ofBijective _ ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hi)
      (by rw [Subspace.dual_finrank_eq]; exact hdim))).1 hi⟩

theorem pairingEquiv_apply {A C : Submodule K V}
    (hinj : ∀ a ∈ A, (∀ c ∈ C, bform Q a c = 0) → a = 0) (hdim : finrank K C ≤ finrank K A)
    (a : A) (c : C) : pairingEquiv hinj hdim a c = bform Q a c := rfl

/-- Every functional on `C` is `b(a, ·)` for some `a ∈ A`, under the hypotheses of
`pairingEquiv`. -/
theorem exists_bform_eq {A C : Submodule K V}
    (hinj : ∀ a ∈ A, (∀ c ∈ C, bform Q a c = 0) → a = 0) (hdim : finrank K C ≤ finrank K A)
    (f : Module.Dual K C) : ∃ a ∈ A, ∀ c : C, bform Q a c = f c := by
  refine ⟨(pairingEquiv hinj hdim).symm f, ((pairingEquiv hinj hdim).symm f).2, fun c => ?_⟩
  rw [← pairingEquiv_apply hinj hdim, LinearEquiv.apply_symm_apply]

/-- Injectivity of `a ↦ b(a, ·)|_C` bounds `dim A ≤ dim C`. -/
theorem finrank_le_of_pairing {A C : Submodule K V}
    (hinj : ∀ a ∈ A, (∀ c ∈ C, bform Q a c = 0) → a = 0) : finrank K A ≤ finrank K C := by
  have hi : Function.Injective (LinearMap.domRestrict₁₂ (bform Q) A C) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    exact Subtype.ext (hinj a a.2 fun c hc => congr($ha ⟨c, hc⟩))
  have := LinearMap.finrank_le_finrank_of_injective hi
  rwa [Subspace.dual_finrank_eq] at this

end Dual

section Dual2

variable [FiniteDimensional K V]

/-- **The isotropic dual of an `s`-stable totally isotropic subspace** `A` of an `s`-stable
nondegenerate `N`: an `s`-stable totally isotropic `A' ⊆ N` in perfect duality with `A`.  With an
`s`-stable complement `C` of `N ∩ A^⊥` in `N` and `φ : C → A`, `b(φ c, c') = b(c, c')`,
`A' = {c − ½ φ c}`. -/
theorem exists_isotropic_dual (hinj : Function.Injective s) (hs : ∀ v, Q (s v) = Q v)
    (hss : s.IsSemisimple) {N A : Submodule K V} (hN : N ∈ s.invtSubmodule)
    (hNd : IsNondegOn (bform Q) N) (hAN : A ≤ N) (hA : A ∈ s.invtSubmodule)
    (hAi : IsTotallyIsotropic Q A) :
    ∃ A' : Submodule K V, A' ≤ N ∧ A' ∈ s.invtSubmodule ∧ IsTotallyIsotropic Q A' ∧
      (∀ a ∈ A, (∀ a' ∈ A', bform Q a a' = 0) → a = 0) ∧
      (∀ a' ∈ A', (∀ a ∈ A, bform Q a a' = 0) → a' = 0) ∧ finrank K A' = finrank K A := by
  set P := N ⊓ (bform Q).orthogonal A with hPdef
  have hP : P ∈ s.invtSubmodule := inf_orthogonal_mem_invtSubmodule hinj hs hN hA
  obtain ⟨C₀, hC₀, hcompl⟩ := Module.End.isSemisimple_iff.1 hss P hP
  set C := C₀ ⊓ N with hCdef
  have hC : C ∈ s.invtSubmodule := (s.invtSubmodule).infClosed hC₀ hN
  have hCN : C ≤ N := inf_le_right
  have hPC : P ⊔ C = N := by
    rw [hCdef, ← sup_inf_assoc_of_le C₀ (inf_le_left : P ≤ N), hcompl.sup_eq_top, top_inf_eq]
  have hPC' : ∀ c ∈ C, c ∈ P → c = 0 := fun c hc hp =>
    (Submodule.disjoint_def.1 hcompl.disjoint) c hp hc.1
  have hC1 : ∀ c ∈ C, (∀ a ∈ A, bform Q a c = 0) → c = 0 := fun c hc h =>
    hPC' c hc ⟨hCN hc, (LinearMap.BilinForm.mem_orthogonal_iff).2 fun a ha => h a ha⟩
  have hA1 : ∀ a ∈ A, (∀ c ∈ C, bform Q a c = 0) → a = 0 := by
    intro a ha h
    refine hNd a (hAN ha) fun y hy => ?_
    rw [← hPC] at hy
    obtain ⟨p, hp, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add, h c hc, add_zero]
    exact (LinearMap.BilinForm.mem_orthogonal_iff.1 hp.2) a ha
  have hC1' : ∀ c ∈ C, (∀ a ∈ A, bform Q c a = 0) → c = 0 := fun c hc h =>
    hC1 c hc fun a ha => by rw [bform_comm]; exact h a ha
  have hdimC : finrank K C ≤ finrank K A := finrank_le_of_pairing hC1'
  have hdimA : finrank K A ≤ finrank K C := finrank_le_of_pairing hA1
  set ψ := pairingEquiv hA1 hdimC
  let β : C →ₗ[K] Module.Dual K C := LinearMap.domRestrict₁₂ (bform Q) C C
  let φ : C →ₗ[K] A := ψ.symm.toLinearMap ∘ₗ β
  have hφ : ∀ c c' : C, bform Q (φ c) c' = bform Q c c' := fun c c' => by
    rw [← pairingEquiv_apply hA1 hdimC]
    change ψ (ψ.symm (β c)) c' = _
    rw [LinearEquiv.apply_symm_apply]; rfl
  let τ : C →ₗ[K] V := C.subtype - (⅟2 : K) • (A.subtype ∘ₗ φ)
  have hτ : ∀ c : C, τ c = (c : V) - (⅟2 : K) • (φ c : V) := fun c => rfl
  -- `φ` commutes with `s`
  have hsC : ∀ c : C, s c ∈ C := fun c => hC c.2
  have hφs : ∀ c : C, (φ ⟨s c, hsC c⟩ : V) = s (φ c) := by
    intro c
    have hd : (φ ⟨s c, hsC c⟩ : V) - s (φ c) ∈ A := A.sub_mem (φ _).2 (hA (φ c).2)
    refine sub_eq_zero.1 (hA1 _ hd fun c' hc' => ?_)
    obtain ⟨c'', hc'', rfl⟩ := exists_preimage_of_mem_invtSubmodule hinj hC hc'
    rw [map_sub, LinearMap.sub_apply, hφ ⟨s c, hsC c⟩ ⟨s c'', hsC ⟨c'', hc''⟩⟩, bform_map_map hs,
      bform_map_map hs]
    exact sub_eq_zero.2 (hφ c ⟨c'', hc''⟩).symm
  have hτinj : ∀ c : C, τ c = 0 → c = 0 := by
    intro c h
    rw [hτ, sub_eq_zero] at h
    have hcA : (c : V) ∈ A := h ▸ A.smul_mem _ (φ c).2
    exact Subtype.ext (hC1 c c.2 fun a ha => bform_eq_zero_of_isTotallyIsotropic hAi ha hcA)
  refine ⟨LinearMap.range τ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    rw [hτ]; exact N.sub_mem (hCN c.2) (N.smul_mem _ (hAN (φ c).2))
  · rintro _ ⟨c, rfl⟩
    refine ⟨⟨s c, hsC c⟩, ?_⟩
    rw [hτ, hτ, map_sub, map_smul, hφs]
  · rintro _ ⟨c, rfl⟩
    rw [← bform_self, hτ]
    have h1 := hφ c c
    have h2 : bform Q (φ c) (φ c) = 0 :=
      bform_eq_zero_of_isTotallyIsotropic hAi (φ c).2 (φ c).2
    have h3 : bform Q c (φ c) = bform Q c c := by rw [bform_comm, h1]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h1,
      h2, h3]
    have : (⅟2 : K) + ⅟2 = 1 := by rw [← two_mul, mul_invOf_self]
    linear_combination (-(bform Q c c)) * this
  · intro a ha h
    refine hA1 a ha fun c hc => ?_
    have h1 := h _ ⟨⟨c, hc⟩, rfl⟩
    rw [hτ, map_sub, map_smul, bform_eq_zero_of_isTotallyIsotropic hAi ha (φ _).2, smul_zero,
      sub_zero] at h1
    exact h1
  · rintro _ ⟨c, rfl⟩ h
    have hc0 : c = 0 := Subtype.ext (hC1 c c.2 fun a ha => by
      have h1 := h a ha
      rwa [hτ, map_sub, map_smul, bform_eq_zero_of_isTotallyIsotropic hAi ha (φ c).2, smul_zero,
        sub_zero] at h1)
    rw [hc0, map_zero]
  · rw [LinearMap.finrank_range_of_inj]
    · exact le_antisymm hdimC hdimA
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; exact hτinj

/-- **Splitting off `A ⊕ A'`**: for totally isotropic `A, A' ⊆ N` in perfect duality, `N` is the
direct sum of `A ⊕ A'` and `R = N ∩ (A ⊕ A')^⊥`, on which `b` is nondegenerate. -/
theorem split_of_dual {N A A' : Submodule K V} (hNd : IsNondegOn (bform Q) N) (hAN : A ≤ N)
    (hA'N : A' ≤ N) (hAi : IsTotallyIsotropic Q A) (hA'i : IsTotallyIsotropic Q A')
    (h1 : ∀ a ∈ A, (∀ a' ∈ A', bform Q a a' = 0) → a = 0)
    (h2 : ∀ a' ∈ A', (∀ a ∈ A, bform Q a a' = 0) → a' = 0) (hdim : finrank K A' = finrank K A) :
    (A ⊔ A') ⊔ (N ⊓ (bform Q).orthogonal (A ⊔ A')) = N ∧
      Disjoint (A ⊔ A') (N ⊓ (bform Q).orthogonal (A ⊔ A')) ∧
      IsNondegOn (bform Q) (N ⊓ (bform Q).orthogonal (A ⊔ A')) ∧ Disjoint A A' := by
  set R := N ⊓ (bform Q).orthogonal (A ⊔ A') with hRdef
  have h2' : ∀ a' ∈ A', (∀ a ∈ A, bform Q a' a = 0) → a' = 0 := fun a' ha' h =>
    h2 a' ha' fun a ha => by rw [bform_comm]; exact h a ha
  have hmemR : ∀ v, v ∈ R ↔ v ∈ N ∧ ∀ y ∈ A ⊔ A', bform Q y v = 0 := fun v => by
    simp only [hRdef, Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff]
  have hsup : (A ⊔ A') ⊔ R = N := by
    refine le_antisymm (sup_le (sup_le hAN hA'N) inf_le_left) fun v hv => ?_
    obtain ⟨a, ha, hav⟩ := exists_bform_eq h1 hdim.le ((bform Q v).domRestrict A')
    obtain ⟨a', ha', hav'⟩ := exists_bform_eq h2' hdim.ge ((bform Q v).domRestrict A)
    have hr : v - a - a' ∈ R := by
      refine (hmemR _).2 ⟨N.sub_mem (N.sub_mem hv (hAN ha)) (hA'N ha'), fun y hy => ?_⟩
      obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hy
      have e1 := hav ⟨y2, hy2⟩
      have e2 := hav' ⟨y1, hy1⟩
      simp only [LinearMap.domRestrict_apply] at e1 e2
      simp only [map_add, map_sub, LinearMap.add_apply]
      rw [bform_eq_zero_of_isTotallyIsotropic hAi hy1 ha,
        bform_eq_zero_of_isTotallyIsotropic hA'i hy2 ha', bform_comm Q y1 v, bform_comm Q y1 a',
        bform_comm Q y2 v, bform_comm Q y2 a, e1, e2]
      ring
    have : v = (a + a') + (v - a - a') := by abel
    rw [this]
    exact add_mem (Submodule.mem_sup_left (Submodule.add_mem_sup ha ha'))
      (Submodule.mem_sup_right hr)
  have hdisj : Disjoint (A ⊔ A') R := by
    rw [Submodule.disjoint_def]
    intro y hy hyR
    obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hy
    have hR := ((hmemR _).1 hyR).2
    have ha'0 : a' = 0 := h2 a' ha' fun x hx => by
      have := hR x (Submodule.mem_sup_left hx)
      rwa [map_add, bform_eq_zero_of_isTotallyIsotropic hAi hx ha, zero_add] at this
    subst ha'0
    rw [add_zero] at hR ⊢
    exact h1 a ha fun x hx => by rw [bform_comm]; exact hR x (Submodule.mem_sup_right hx)
  refine ⟨hsup, hdisj, fun r hr h => ?_, ?_⟩
  · refine hNd r hr.1 fun y hy => ?_
    rw [← hsup] at hy
    obtain ⟨z, hz, y', hy', rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add, h y' hy', add_zero, bform_comm]
    exact ((hmemR _).1 hr).2 z hz
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    exact h1 x hx fun a' ha' => bform_eq_zero_of_isTotallyIsotropic hA'i hx' ha'

end Dual2

/-! ## The grading -/

omit [Invertible (2 : K)] in
theorem span_range_coe_basis {A : Submodule K V} {κ : Type*} (e : Basis κ K A) :
    span K (range fun i => (e i : V)) = A := by
  rw [show (range fun i => (e i : V)) = A.subtype '' range e from Set.range_comp _ _,
    Submodule.span_image, e.span_eq, Submodule.map_subtype_top]

omit [Invertible (2 : K)] in
theorem linearIndependent_coe_basis {A : Submodule K V} {κ : Type*} (e : Basis κ K A) :
    LinearIndependent K fun i => (e i : V) :=
  e.linearIndependent.map' A.subtype (Submodule.ker_subtype A)

variable (Q s) in
/-- **A split grading of `N` for `s`**: a basis `b` of `N` with weights `wt` forming a weight
grading of length `n` (`b(bᵢ, bⱼ) = 0` unless `wtᵢ + wtⱼ = 0`, weights in `[−n, n]`, every weight
`1, …, n` occurring, total weight `0`), whose weight spaces are `s`-stable, `s`-irreducible for
positive weights, and with no nonzero `s`-stable totally isotropic subspace in weight `0`. -/
structure IsIsometryGrading (N : Submodule K V) {ι : Type*} [Fintype ι] (b : ι → V)
    (wt : ι → ℤ) (n : ℕ) : Prop where
  linearIndependent : LinearIndependent K b
  span_eq : span K (range b) = N
  orth : ∀ i j, wt i + wt j ≠ 0 → bform Q (b i) (b j) = 0
  wt_le : ∀ i, wt i ≤ n
  neg_le : ∀ i, -(n : ℤ) ≤ wt i
  exists_wt_eq : ∀ w : ℤ, 1 ≤ w → w ≤ n → ∃ i, wt i = w
  sum_wt : ∑ i, wt i = 0
  invt : ∀ w, span K (b '' {i | wt i = w}) ∈ s.invtSubmodule
  irred : ∀ w, 0 < w → ∀ Y ∈ s.invtSubmodule, Y ≤ span K (b '' {i | wt i = w}) →
    Y = ⊥ ∨ Y = span K (b '' {i | wt i = w})
  aniso : ∀ Y ∈ s.invtSubmodule, Y ≤ span K (b '' {i | wt i = 0}) → IsTotallyIsotropic Q Y →
    Y = ⊥

variable [FiniteDimensional K V]

/-- **Existence of a split grading** of every `s`-stable subspace `N` on which `b` is
nondegenerate, by induction on `dim N` (see the module docstring). -/
theorem exists_isIsometryGrading_of_le (hinj : Function.Injective s) (hs : ∀ v, Q (s v) = Q v)
    (hss : s.IsSemisimple) (k : ℕ) :
    ∀ N : Submodule K V, finrank K N = k → N ∈ s.invtSubmodule → IsNondegOn (bform Q) N →
      ∃ (ι : Type) (_ : Fintype ι) (b : ι → V) (wt : ι → ℤ) (n : ℕ),
        IsIsometryGrading Q s N b wt n := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro N hk hN hNd
  classical
  by_cases hex : ∃ Y : Submodule K V, Y ≤ N ∧ Y ∈ s.invtSubmodule ∧ IsTotallyIsotropic Q Y ∧ Y ≠ ⊥
  · have hP : ∃ d, ∃ Y : Submodule K V, Y ≤ N ∧ Y ∈ s.invtSubmodule ∧ IsTotallyIsotropic Q Y ∧
        Y ≠ ⊥ ∧ finrank K Y = d := by
      obtain ⟨Y, h⟩ := hex; exact ⟨_, Y, h.1, h.2.1, h.2.2.1, h.2.2.2, rfl⟩
    obtain ⟨A, hAN, hA, hAi, hA0, hAd⟩ := Nat.find_spec hP
    have hmin : ∀ Y ≤ N, Y ∈ s.invtSubmodule → IsTotallyIsotropic Q Y → Y ≠ ⊥ →
        finrank K A ≤ finrank K Y := fun Y h1 h2 h3 h4 =>
      hAd ▸ Nat.find_min' hP ⟨Y, h1, h2, h3, h4, rfl⟩
    have hirr : ∀ Y ∈ s.invtSubmodule, Y ≤ A → Y = ⊥ ∨ Y = A := by
      intro Y hY hYA
      by_cases h0 : Y = ⊥
      · exact Or.inl h0
      · exact Or.inr (Submodule.eq_of_le_of_finrank_le hYA
          (hmin Y (hYA.trans hAN) hY (fun y hy => hAi y (hYA hy)) h0))
    obtain ⟨A', hA'N, hA', hA'i, h1, h2, hdim⟩ :=
      exists_isotropic_dual hinj hs hss hN hNd hAN hA hAi
    obtain ⟨hsup, hdisj, hRnd, hAA⟩ := split_of_dual hNd hAN hA'N hAi hA'i h1 h2 hdim
    set R := N ⊓ (bform Q).orthogonal (A ⊔ A') with hRdef
    have hR : R ∈ s.invtSubmodule :=
      inf_orthogonal_mem_invtSubmodule hinj hs hN ((s.invtSubmodule).supClosed hA hA')
    have hApos : 0 < finrank K A := by
      rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]; exact hA0
    have hRk : finrank K R < k := by
      have e := Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ A') R
      rw [hsup, hdisj.eq_bot, finrank_bot, add_zero] at e
      have : finrank K A ≤ finrank K ↥(A ⊔ A') := Submodule.finrank_mono le_sup_left
      omega
    obtain ⟨ι, _, b, wt, n, hg⟩ := ih _ hRk R rfl hR hRnd
    set dA := finrank K A with hdA
    set dA' := finrank K A' with hdA'
    let eA : Fin dA → V := fun i => (Module.finBasis K A i : V)
    let eA' : Fin dA' → V := fun i => (Module.finBasis K A' i : V)
    have hspA : span K (range eA) = A := span_range_coe_basis _
    have hspA' : span K (range eA') = A' := span_range_coe_basis _
    let c : Fin dA ⊕ Fin dA' → ℤ := Sum.elim (fun _ => (n : ℤ) + 1) (fun _ => -((n : ℤ) + 1))
    let b' : ι ⊕ (Fin dA ⊕ Fin dA') → V := Sum.elim b (Sum.elim eA eA')
    let wt' : ι ⊕ (Fin dA ⊕ Fin dA') → ℤ := Sum.elim wt c
    have hspb : span K (range b) = R := hg.span_eq
    have hbR : ∀ i, b i ∈ R := fun i => hspb ▸ Submodule.subset_span (mem_range_self i)
    have hpiece : ∀ w, span K (b' '' {i | wt' i = w}) = span K (b '' {i | wt i = w}) ⊔
        ((if w = n + 1 then A else ⊥) ⊔ (if w = -((n : ℤ) + 1) then A' else ⊥)) := by
      intro w
      rw [image_sumElim, Submodule.span_union, image_sumElim, Submodule.span_union]
      congr 2
      · by_cases hw : w = n + 1
        · rw [ite_eq_left hw, ← hspA]
          congr 1
          ext v; simp [eA, c, wt', hw]
        · rw [ite_eq_right hw, Submodule.span_eq_bot]
          rintro _ ⟨j, hj, rfl⟩
          exact absurd hj.symm hw
      · by_cases hw : w = -((n : ℤ) + 1)
        · rw [ite_eq_left hw, ← hspA']
          congr 1
          ext v; simp [eA', c, wt', hw]
        · rw [ite_eq_right hw, Submodule.span_eq_bot]
          rintro _ ⟨j, hj, rfl⟩
          exact absurd hj.symm hw
    have hold : ∀ w, (n : ℤ) < w ∨ w < -(n : ℤ) → span K (b '' {i | wt i = w}) = ⊥ := by
      intro w hw
      rw [Submodule.span_eq_bot]
      rintro _ ⟨i, hi, rfl⟩
      have := hg.wt_le i; have := hg.neg_le i
      simp only [mem_ofPred_eq] at hi
      omega
    refine ⟨_, inferInstance, b', wt', n + 1, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine hg.linearIndependent.sum_type ?_ ?_
      · refine (linearIndependent_coe_basis _).sum_type (linearIndependent_coe_basis _) ?_
        rw [hspA, hspA']; exact hAA
      · rw [hspb, Sum.elim_range, Submodule.span_union, hspA, hspA']; exact hdisj.symm
    · rw [Sum.elim_range, Sum.elim_range, Submodule.span_union, Submodule.span_union, hspb, hspA,
        hspA', sup_comm]
      exact hsup
    · have hRA : ∀ r ∈ R, ∀ y ∈ A ⊔ A', bform Q r y = 0 := fun r hr y hy => by
        rw [bform_comm]
        exact LinearMap.BilinForm.mem_orthogonal_iff.1 hr.2 y hy
      have hAA' : ∀ j, Sum.elim eA eA' j ∈ A ⊔ A' := by
        rintro (j | j)
        · exact Submodule.mem_sup_left (Module.finBasis K A j).2
        · exact Submodule.mem_sup_right (Module.finBasis K A' j).2
      rintro (i | (j | j)) (i' | (j' | j')) h
      · exact hg.orth i i' h
      · exact hRA _ (hbR i) _ (hAA' (Sum.inl j'))
      · exact hRA _ (hbR i) _ (hAA' (Sum.inr j'))
      · rw [bform_comm]; exact hRA _ (hbR i') _ (hAA' (Sum.inl j))
      · exact bform_eq_zero_of_isTotallyIsotropic hAi (Module.finBasis K A j).2
          (Module.finBasis K A j').2
      · exact absurd (by simp [wt', c]) h
      · rw [bform_comm]; exact hRA _ (hbR i') _ (hAA' (Sum.inr j))
      · exact absurd (by simp [wt', c]) h
      · exact bform_eq_zero_of_isTotallyIsotropic hA'i (Module.finBasis K A' j).2
          (Module.finBasis K A' j').2
    · rintro (i | (j | j))
      · have := hg.wt_le i; simp only [wt', Sum.elim_inl]; push_cast; omega
      · simp [wt', c]
      · simp only [wt', c, Sum.elim_inr]; push_cast; omega
    · rintro (i | (j | j))
      · have := hg.neg_le i; simp only [wt', Sum.elim_inl]; push_cast; omega
      · simp only [wt', c, Sum.elim_inr, Sum.elim_inl]; push_cast; omega
      · simp [wt', c]
    · intro w h1w h2w
      by_cases hw : w = n + 1
      · exact ⟨Sum.inr (Sum.inl ⟨0, hApos⟩), by simp [wt', c, hw]⟩
      · obtain ⟨i, hi⟩ := hg.exists_wt_eq w h1w (by push_cast at h2w; omega)
        exact ⟨Sum.inl i, hi⟩
    · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [wt', c, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_neg, hdim]
      rw [hg.sum_wt]
      abel
    · intro w
      rw [hpiece]
      refine (s.invtSubmodule).supClosed (hg.invt w) ((s.invtSubmodule).supClosed ?_ ?_)
      · split_ifs
        · exact hA
        · exact Module.End.invtSubmodule.bot_mem s
      · split_ifs
        · exact hA'
        · exact Module.End.invtSubmodule.bot_mem s
    · intro w hw0
      rw [hpiece]
      by_cases hw : w = n + 1
      · rw [hold w (Or.inl (by omega)), ite_eq_left hw, ite_eq_right (by omega), sup_bot_eq, bot_sup_eq]
        exact hirr
      · rw [ite_eq_right hw, ite_eq_right (by omega), sup_bot_eq, sup_bot_eq]
        exact hg.irred w hw0
    · intro Y hY hY0 hYi
      rw [hpiece, ite_eq_right (by omega), ite_eq_right (by omega), sup_bot_eq, sup_bot_eq] at hY0
      exact hg.aniso Y hY hY0 hYi
  · push Not at hex
    let e := Module.finBasis K N
    have hsp : span K (range fun i => (e i : V)) = N := span_range_coe_basis e
    have hpiece : ∀ w, span K ((fun i => (e i : V)) '' {i | (0 : Fin (finrank K N) → ℤ) i = w}) =
        if w = 0 then N else ⊥ := by
      intro w
      split_ifs with hw
      · rw [show {i | (0 : Fin (finrank K N) → ℤ) i = w} = univ from
          eq_univ_of_forall fun i => hw.symm, image_univ]
        exact hsp
      · rw [Submodule.span_eq_bot]
        rintro _ ⟨j, hj, rfl⟩
        exact absurd hj.symm hw
    refine ⟨Fin (finrank K N), inferInstance, fun i => (e i : V), 0, 0,
      linearIndependent_coe_basis e, hsp, fun i j h => absurd (by simp) h, fun _ => le_rfl,
      fun _ => by simp, fun w h1 h2 => by omega, by simp, fun w => ?_, fun w hw Y _ hY => ?_,
      fun Y hY hYN hYi => ?_⟩
    · rw [hpiece]; split_ifs
      · exact hN
      · exact Module.End.invtSubmodule.bot_mem s
    · rw [hpiece, ite_eq_right hw.ne'] at hY ⊢
      exact Or.inl (le_bot_iff.1 hY)
    · rw [hpiece, ite_eq_left rfl] at hYN
      exact hex Y hYN hY hYi

/-- **The split grading of a semisimple isometry** of a nondegenerate quadratic space
(`IsIsometryGrading`, see the module docstring). -/
theorem exists_isIsometryGrading (hQ : (bform Q).Nondegenerate) (hs : ∀ v, Q (s v) = Q v)
    (hss : s.IsSemisimple) :
    ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι K V) (wt : ι → ℤ) (n : ℕ),
      IsIsometryGrading Q s ⊤ b wt n := by
  obtain ⟨ι, _, b, wt, n, hg⟩ := exists_isIsometryGrading_of_le (injective_of_isometry hQ hs) hs
    hss _ ⊤ rfl (Module.End.invtSubmodule.top_mem s) fun x _ h => hQ.1 x fun y => h y trivial
  refine ⟨ι, inferInstance, Basis.mk hg.linearIndependent (by rw [hg.span_eq]), wt, n, ?_⟩
  simpa only [Basis.coe_mk] using hg

end GSpinGGP
