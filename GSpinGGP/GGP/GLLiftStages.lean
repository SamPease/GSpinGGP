/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.GLLift
import GSpinGGP.GGP.LeviDiagConj

/-!
# The projection to the Levi quotient in stages

Let `e, f` be a hyperbolic frame of `(V, Q)` with complement `V'` and `e', f'` a hyperbolic frame of
`V'` with complement `V''`.  Together they are a hyperbolic frame of `V` with complement `V''`
(`isHypFrame_append`).  Let `P`, `P'`, `P''` be the stabilizers of `Z = ⟨e⟩` in `GSpin(V)`, of
`Z' = ⟨e'⟩` in `GSpin(V')` and of `Z ⊕ Z'` in `GSpin(V)`, with the projections `flagProj` to
`GL(Z) × GSpin(V')`, `GL(Z') × GSpin(V'')` and `GL(Z ⊕ Z') × GSpin(V'')`.  For `p ∈ P` with
projection `(a, h)`:

* `mem_flagStab_append_iff`: `p ∈ P''` if and only if `h ∈ P'`;
* `flagProj_append_fst`, `flagProj_append_snd`: then the projection of `p` to `GL(Z ⊕ Z')` is block
  upper triangular with diagonal blocks `a` and the `GL(Z')`-component of `h`, and the two
  components in `GSpin(V'')` agree.

This is the group theory behind induction in stages from `P ∩ P''` (Thesis §9.3).
Unified: any field with `2` invertible.
-/

noncomputable section

open CliffordAlgebra Module QuadraticMap

namespace GSpinGGP

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {V' : Type*} [AddCommGroup V'] [Module K V']
variable {V'' : Type*} [AddCommGroup V''] [Module K V'']
variable {Q : QuadraticForm K V} {Q' : QuadraticForm K V'} {Q'' : QuadraticForm K V''}
  {j : Q' →qᵢ Q} {j' : Q'' →qᵢ Q'}
variable {n k : ℕ} {e f : Fin n → V} {e' f' : Fin k → V'}

/-! ## 1. The glued frame -/

section Append

/-- **The glued frame**, in the order `e, j ∘ e'`.  Unified: any field. -/
theorem isHypFrame_append (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f)
    (hF' : IsHypFrame Q' (LinearMap.range j'.toLinearMap) e' f') :
    IsHypFrame Q (LinearMap.range (j.comp j').toLinearMap)
      (Fin.append e (j ∘ e')) (Fin.append f (j ∘ f')) := by
  have he : ∀ y i, polar Q (j y) (e i) = 0 := fun y i => ((hF.mem_iff _).1 ⟨y, rfl⟩ i).1
  have hf : ∀ y i, polar Q (j y) (f i) = 0 := fun y i => ((hF.mem_iff _).1 ⟨y, rfl⟩ i).2
  have he' : ∀ y i, polar Q (e i) (j y) = 0 := fun y i => by rw [polar_comm]; exact he y i
  have hjj : ∀ x y, polar Q (j x) (j y) = polar Q' x y := polar_isometry j
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun v => ?_⟩
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;>
      refine Fin.addCases (fun b => ?_) (fun b => ?_) b <;>
      simp [hF.polar_ee, hF'.polar_ee, he, he', hjj]
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;>
      refine Fin.addCases (fun b => ?_) (fun b => ?_) b <;>
      simp [hF.polar_ff, hF'.polar_ff, hf, hjj, polar_comm Q (f _) (j _)]
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;>
      refine Fin.addCases (fun b => ?_) (fun b => ?_) b <;>
      simp [hF.polar_ef, hF'.polar_ef, hf, he', hjj, Fin.ext_iff] <;> omega
  · constructor
    · rintro ⟨y, rfl⟩ i
      change polar Q (j (j' y)) _ = 0 ∧ polar Q (j (j' y)) _ = 0
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [he, hf]
      · simpa [hjj] using (hF'.mem_iff _).1 ⟨y, rfl⟩ i
    · intro h
      obtain ⟨y, rfl⟩ := (hF.mem_iff v).2 fun i => by simpa using h (Fin.castAdd k i)
      obtain ⟨z, rfl⟩ := (hF'.mem_iff y).2 fun i => by
        have := h (Fin.natAdd n i)
        simp only [Fin.append_right, Function.comp_apply] at this
        exact ⟨(hjj _ _).symm.trans this.1, (hjj _ _).symm.trans this.2⟩
      exact ⟨z, rfl⟩

/-- The span of the glued family is `Z + j(Z')`. -/
theorem span_range_append (e : Fin n → V) (e' : Fin k → V') (j : Q' →qᵢ Q) :
    Submodule.span K (Set.range (Fin.append e (j ∘ e'))) =
      Submodule.span K (Set.range e) ⊔ (Submodule.span K (Set.range e')).map j.toLinearMap := by
  rw [Submodule.map_span, ← Submodule.span_union, ← Set.range_comp]
  congr 1
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun i => .inl ⟨i, by simp⟩) (fun i => .inr ⟨i, by simp⟩) i
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd k i, by simp⟩
    · exact ⟨Fin.natAdd n i, by simp⟩

end Append

variable [Invertible (2 : K)] [FiniteDimensional K V]

/-! ## 2. Lifts of the two general linear groups -/

/-- The image of `glLift`: the elements preserving `⟨e⟩` and `⟨f⟩`, fixing `W` and lying in
`1 + Σ eᵢ C(V)`. -/
theorem mem_range_glLift_iff {W : Submodule K V} (hQ : IsNondeg Q) (hF : IsHypFrame Q W e f)
    {s : GSpin Q} : s ∈ (glLift hQ hF).range ↔
      (∀ i, specP Q s (e i) ∈ Submodule.span K (Set.range e)) ∧
      (∀ i, specP Q s (f i) ∈ Submodule.span K (Set.range f)) ∧ (∀ w ∈ W, specP Q s w = w) ∧
      ∃ c : Fin n → CliffordAlgebra Q,
        ((s : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 1 + ∑ i, ι Q (e i) * c i := by
  constructor
  · rintro ⟨g, rfl⟩
    have h := isGLLift_glLift hQ hF g
    refine ⟨fun i => ?_, h.apply_f, h.apply_of_mem, h.exists_eq⟩
    rw [h.apply_e]
    exact Submodule.sum_smul_mem _ _ fun l _ => Submodule.subset_span ⟨l, rfl⟩
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨g, hg⟩ := exists_gl_of_specP_mem_span hF h1
    exact ⟨g, (glLift_eq_iff hQ hF).2 ⟨hg, h2, h3, h4⟩⟩

variable [FiniteDimensional K V'] [FiniteDimensional K V'']
variable (hQ : IsNondeg Q) (hQ' : IsNondeg Q') (hQ'' : IsNondeg Q'')
  (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f)
  (hF' : IsHypFrame Q' (LinearMap.range j'.toLinearMap) e' f')

omit [FiniteDimensional K V'] [FiniteDimensional K V''] in
/-- `GL(Z) ⊆ GL(Z ⊕ Z')`, compatibly with the lifts. -/
theorem glLift_mem_range_append (a : GL (Fin n) K) :
    glLift hQ hF a ∈ (glLift hQ (isHypFrame_append hF hF')).range := by
  obtain ⟨h1, h2, h3, c, hc⟩ := (mem_range_glLift_iff hQ hF).1 ⟨a, rfl⟩
  have hj : ∀ y, specP Q (glLift hQ hF a) (j y) = j y := fun y => h3 _ ⟨y, rfl⟩
  refine (mem_range_glLift_iff hQ _).2 ⟨fun i => ?_, fun i => ?_, ?_, Fin.append c 0, ?_⟩
  · rw [span_range_append]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact Submodule.mem_sup_left (h1 i)
    · rw [Fin.append_right, Function.comp_apply, hj]
      exact Submodule.mem_sup_right ⟨_, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  · rw [span_range_append]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact Submodule.mem_sup_left (h2 i)
    · rw [Fin.append_right, Function.comp_apply, hj]
      exact Submodule.mem_sup_right ⟨_, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  · rintro _ ⟨y, rfl⟩; exact hj _
  · rw [hc, Fin.sum_univ_add]; simp

omit [FiniteDimensional K V''] in
/-- `GL(Z') ⊆ GL(Z ⊕ Z')`, compatibly with the lifts. -/
theorem map_glLift_mem_range_append (a : GL (Fin k) K) :
    GSpin.map j hQ' (glLift hQ' hF' a) ∈ (glLift hQ (isHypFrame_append hF hF')).range := by
  obtain ⟨h1, h2, h3, c, hc⟩ := (mem_range_glLift_iff hQ' hF').1 ⟨a, rfl⟩
  set s := glLift hQ' hF' a
  refine (mem_range_glLift_iff hQ _).2
    ⟨fun i => ?_, fun i => ?_, ?_, Fin.append 0 (CliffordAlgebra.map j ∘ c), ?_⟩
  · rw [span_range_append]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, specP_map_apply_of_orth j hQ' _ fun y => hF.polar_map_e y i]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Fin.append_right, Function.comp_apply, specP_map_apply]
      exact Submodule.mem_sup_right ⟨_, h1 i, rfl⟩
  · rw [span_range_append]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, specP_map_apply_of_orth j hQ' _ fun y => hF.polar_map_f y i]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Fin.append_right, Function.comp_apply, specP_map_apply]
      exact Submodule.mem_sup_right ⟨_, h2 i, rfl⟩
  · rintro _ ⟨y, rfl⟩
    change specP Q _ (j (j' y)) = j (j' y)
    rw [specP_map_apply]
    exact congrArg j (h3 _ ⟨y, rfl⟩)
  · rw [GSpin.coe_map, hc, Fin.sum_univ_add]; simp

/-! ## 3. The projection of the glued frame -/

section Proj

variable {FL : IsotropicFlag Q} (hlen : FL.len ≤ 1)
  (htop : FL.top = Submodule.span K (Set.range e))
  {FL' : IsotropicFlag Q'} (hlen' : FL'.len ≤ 1)
  (htop' : FL'.top = Submodule.span K (Set.range e'))
  {FL'' : IsotropicFlag Q} (hlen'' : FL''.len ≤ 1)
  (htop'' : FL''.top = Submodule.span K (Set.range (Fin.append e (j ∘ e'))))

/-- The entries of the `GL(Z')`-component are matrix coefficients of `p`. -/
theorem flagProj_fst_apply (p : ↥(flagStab FL)) (i l : Fin n) :
    ((flagProj hQ hQ' hF hlen htop p).1 : Matrix (Fin n) (Fin n) K) i l =
      polar Q (specP Q (p : GSpin Q) (e l)) (f i) := by
  rw [specP_e_of_mem_flagStab hQ hQ' hF hlen htop, hF.polar_sum_e_f]

omit [FiniteDimensional K V''] in
include hlen'' htop'' hlen' htop' in
/-- `p ∈ P` stabilizes `Z ⊕ Z'` if and only if its component in `GSpin(V')` stabilizes `Z'`. -/
theorem mem_flagStab_append_iff (p : ↥(flagStab FL)) :
    (p : GSpin Q) ∈ flagStab FL'' ↔ (flagProj hQ hQ' hF hlen htop p).2 ∈ flagStab FL' := by
  rw [mem_flagStab_iff_of_len_le_one hlen'' htop'', mem_flagStab_iff_of_len_le_one hlen' htop',
    span_range_append]
  have hpe := (mem_flagStab_iff_of_len_le_one hlen htop).1 p.2
  have hpj := fun l => specP_sub_mem_of_mem_flagStab hQ hQ' hF hlen htop p (e' l)
  rw [htop] at hpj
  set h := (flagProj hQ hQ' hF hlen htop p).2
  constructor
  · intro H l
    have h1 := H (Fin.natAdd n l)
    rw [Fin.append_right, Function.comp_apply] at h1
    have h2 := sub_mem h1 (Submodule.mem_sup_left (hpj l))
    rw [sub_sub_cancel] at h2
    obtain ⟨z, hz, _, ⟨y, hy, rfl⟩, h3⟩ := Submodule.mem_sup.1 h2
    have h4 : j (specP Q' h (e' l) - y) ∈ FL.top := by
      rw [htop, map_sub, ← h3]
      change z + j y - j y ∈ _
      rwa [add_sub_cancel_right]
    rwa [sub_eq_zero.1 (eq_zero_of_map_mem_top hQ' hF htop h4)]
  · intro H i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact Submodule.mem_sup_left (hpe i)
    · rw [Fin.append_right, Function.comp_apply, ← sub_add_cancel (specP Q _ _)
        (j (specP Q' h (e' i)))]
      exact add_mem (Submodule.mem_sup_left (hpj i)) (Submodule.mem_sup_right ⟨_, H i, rfl⟩)

/-- **The `GL(Z ⊕ Z')`-component is block upper triangular**, with diagonal blocks the two
successive general linear components. -/
theorem flagProj_append_fst (p : ↥(flagStab FL))
    (h' : (flagProj hQ hQ' hF hlen htop p).2 ∈ flagStab FL') (h'' : (p : GSpin Q) ∈ flagStab FL'') :
    let A := (flagProj hQ hQ'' (isHypFrame_append hF hF') hlen'' htop'' ⟨p, h''⟩).1
    (∀ i l, A (Fin.castAdd k i) (Fin.castAdd k l) = (flagProj hQ hQ' hF hlen htop p).1 i l) ∧
    (∀ i l, A (Fin.natAdd n i) (Fin.castAdd k l) = 0) ∧
    ∀ i l, A (Fin.natAdd n i) (Fin.natAdd n l) =
      (flagProj hQ' hQ'' hF' hlen' htop' ⟨_, h'⟩).1 i l := by
  have hz : ∀ z ∈ Submodule.span K (Set.range e), ∀ y, polar Q z (j y) = 0 := fun z hz y => by
    rw [polar_eq_two_mul_bform, LinearMap.BilinForm.mem_orthogonal_iff.1
      (mem_orthogonal_span_range_iff.2 (hF.polar_map_e y)) z hz, mul_zero]
  refine ⟨fun i l => ?_, fun i l => ?_, fun i l => ?_⟩
  · rw [flagProj_fst_apply, flagProj_fst_apply, Fin.append_left, Fin.append_left]
  · rw [flagProj_fst_apply, Fin.append_left, Fin.append_right]
    exact hz _ ((mem_flagStab_iff_of_len_le_one hlen htop).1 p.2 l) _
  · rw [flagProj_fst_apply, flagProj_fst_apply, Fin.append_right, Fin.append_right,
      Function.comp_apply, Function.comp_apply, ← polar_isometry j,
      ← sub_add_cancel (specP Q _ _) (j (specP Q' (flagProj hQ hQ' hF hlen htop p).2 (e' l))),
      polar_add_left, hz _ (htop ▸ specP_sub_mem_of_mem_flagStab hQ hQ' hF hlen htop p (e' l)),
      zero_add]

omit [FiniteDimensional K V'] in
include hlen htop hlen'' htop'' in
/-- An element of `P''` whose `GL(Z ⊕ Z')`-component is block upper triangular lies in `P`. -/
theorem mem_flagStab_of_append (p : ↥(flagStab FL''))
    (h : ∀ i l, (flagProj hQ hQ'' (isHypFrame_append hF hF') hlen'' htop'' p).1
      (Fin.natAdd n i) (Fin.castAdd k l) = 0) : (p : GSpin Q) ∈ flagStab FL := by
  refine (mem_flagStab_iff_of_len_le_one hlen htop).2 fun l => ?_
  have h1 := specP_e_of_mem_flagStab hQ hQ'' (isHypFrame_append hF hF') hlen'' htop'' p
    (Fin.castAdd k l)
  rw [Fin.append_left, Fin.sum_univ_add] at h1
  rw [h1]
  refine add_mem (Submodule.sum_mem _ fun i _ => ?_) (Submodule.sum_mem _ fun i _ => ?_)
  · rw [Fin.append_left]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [h, zero_smul]; exact zero_mem _

/-! The component in `GSpin(V'')`: the unipotent radicals of `P` and of `P'` lie in that of the
full flag of the glued frame, which projects to `1` in `GSpin(V'')`. -/

omit [FiniteDimensional K V'] [FiniteDimensional K V''] in
include hlen htop in
private theorem mem_flagUnip_fullFlag_append {u : GSpin Q} (hu : u ∈ flagUnip FL) :
    u ∈ flagUnip (isHypFrame_append hF hF').fullFlag := by
  have hSO := flagUnip_le_flagUnipSO FL hu
  refine mem_flagUnip_iff_flagUnipSO.2
    ⟨(isHypFrame_append hF hF').mem_flagUnipSO_fullFlag_iff.2 ⟨fun i => ?_, ?_⟩, hu.2.2.2⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, specP_eq_self_of_mem_flagUnipSO hlen hSO
        (htop ▸ Submodule.subset_span ⟨i, rfl⟩), sub_self]
      exact zero_mem _
    · rw [Fin.append_right]
      refine Submodule.span_mono ?_ (htop ▸ hSO.2.2 _ (map_mem_orthogonal_top hF htop (e' i)))
      rintro _ ⟨l, rfl⟩
      exact ⟨Fin.castAdd k l, by
        change (l : ℕ) < n + i
        omega, Fin.append_left _ _ _⟩
  · rintro _ ⟨y, rfl⟩
    rw [span_range_append]
    exact Submodule.mem_sup_left (htop ▸ hSO.2.2 _ (map_mem_orthogonal_top hF htop (j' y)))

omit [FiniteDimensional K V''] in
include hlen' htop' in
private theorem map_mem_flagUnip_fullFlag_append {u : GSpin Q'} (hu : u ∈ flagUnip FL') :
    GSpin.map j hQ' u ∈ flagUnip (isHypFrame_append hF hF').fullFlag := by
  have hSO := flagUnip_le_flagUnipSO FL' hu
  refine mem_flagUnip_iff_flagUnipSO.2
    ⟨(isHypFrame_append hF hF').mem_flagUnipSO_fullFlag_iff.2 ⟨fun i => ?_, ?_⟩, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, specP_map_apply_of_orth j hQ' _ fun y => hF.polar_map_e y i, sub_self]
      exact zero_mem _
    · rw [Fin.append_right, Function.comp_apply, specP_map_apply,
        specP_eq_self_of_mem_flagUnipSO hlen' hSO (htop' ▸ Submodule.subset_span ⟨i, rfl⟩),
        sub_self]
      exact zero_mem _
  · rintro _ ⟨y, rfl⟩
    rw [span_range_append]
    refine Submodule.mem_sup_right ⟨_, htop' ▸ hSO.2.2 _ (map_mem_orthogonal_top hF' htop' y), ?_⟩
    change j (specP Q' u (j' y) - j' y) = specP Q _ (j (j' y)) - j (j' y)
    rw [specP_map_apply, map_sub]
  · have h := hu.2.2.2.map (CliffordAlgebra.map j)
    rwa [map_sub, map_one, ← GSpin.coe_map j hQ'] at h

/-- **The components in `GSpin(V'')` of the two projections agree.** -/
theorem flagProj_append_snd (p : ↥(flagStab FL))
    (h' : (flagProj hQ hQ' hF hlen htop p).2 ∈ flagStab FL') (h'' : (p : GSpin Q) ∈ flagStab FL'') :
    (flagProj hQ hQ'' (isHypFrame_append hF hF') hlen'' htop'' ⟨p, h''⟩).2 =
      (flagProj hQ' hQ'' hF' hlen' htop' ⟨_, h'⟩).2 := by
  let pr := flagProj hQ hQ'' (isHypFrame_append hF hF') hlen'' htop''
  -- elements of `P''` with a given component in `GSpin(V'')`
  let S (x : GSpin Q) (y : GSpin Q'') : Prop := ∃ hx : x ∈ flagStab FL'', (pr ⟨x, hx⟩).2 = y
  have hmul : ∀ {x y x' y'}, S x y → S x' y' → S (x * x') (y * y') := by
    rintro x _ x' _ ⟨hx, rfl⟩ ⟨hx', rfl⟩
    exact ⟨mul_mem hx hx', congrArg Prod.snd (map_mul pr ⟨x, hx⟩ ⟨x', hx'⟩)⟩
  have hL : ∀ x, S (glLeviHom hQ hQ'' (isHypFrame_append hF hF') x) x.2 := fun x =>
    ⟨_, congrArg Prod.snd (flagProj_glLeviHom hQ hQ'' _ hlen'' htop'' x)⟩
  have hgl : ∀ x ∈ (glLift hQ (isHypFrame_append hF hF')).range, S x 1 := by
    rintro _ ⟨g, rfl⟩
    have h := hL (g, 1)
    rwa [glLeviHom_apply, map_one, mul_one] at h
  have hU : ∀ u ∈ flagUnip (isHypFrame_append hF hF').fullFlag, S u 1 := fun u hu =>
    let ⟨h, _, h2⟩ := (mem_flagUnip_fullFlag_iff hQ hQ'' _ hlen'' htop'').1 hu
    ⟨h, h2⟩
  -- `p = glLift a · map j h · u` and `h = glLift a' · map j' y · u'`
  have hu := (flagProj_eq_iff hQ hQ' hF hlen htop (p := p)).1 rfl
  have hu' := (flagProj_eq_iff hQ' hQ'' hF' hlen' htop' (p := ⟨_, h'⟩)).1 rfl
  set x' := flagProj hQ' hQ'' hF' hlen' htop' ⟨_, h'⟩
  set x := flagProj hQ hQ' hF hlen htop p
  have hm : S (GSpin.map j hQ' (GSpin.map j' hQ'' x'.2)) x'.2 := by
    have h := hL (1, x'.2)
    rwa [glLeviHom_apply, map_one, one_mul, GSpin.map_comp] at h
  have h1 : S (GSpin.map j hQ' x.2) x'.2 := by
    have h := hmul (hmul (hgl _ (map_glLift_mem_range_append hQ hQ' hF hF' x'.1)) hm)
      (hU _ (map_mem_flagUnip_fullFlag_append hQ' hF hF' hlen' htop' hu'))
    rwa [← map_mul, ← map_mul, ← glLeviHom_apply hQ' hQ'' hF', mul_inv_cancel_left, one_mul,
      mul_one] at h
  have h2 := hmul (hmul (hgl _ (glLift_mem_range_append hQ hF hF' x.1)) h1)
    (hU _ (mem_flagUnip_fullFlag_append hF hF' hlen htop hu))
  rw [← glLeviHom_apply hQ hQ' hF, mul_inv_cancel_left, one_mul, mul_one] at h2
  exact h2.2

end Proj

end GSpinGGP
