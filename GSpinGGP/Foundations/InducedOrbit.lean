/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalGroups

/-!
# Two notions from parabolic induction of quasi-characters

Waldspurger's formula for the germs of an induced quasi-character (arXiv 0904.0314, §2.3,
pp. 14–15; used in the proof of Thesis Lemma 7.3.1) involves, for a Levi subgroup `M` of a
parabolic `P = MU` of `G`:

* the set `X^M(x)` of `M(F)`-conjugacy classes of elements of `M(F)` that are `G(F)`-conjugate to
  `x` (Waldspurger takes a set of representatives; here the classes themselves:
  `relConjClasses`);
* the indicator `[O : O_M]` of the induced orbit: for nilpotent orbits `O ⊆ 𝔤(F)`,
  `O_M ⊆ 𝔪(F)`, `[O : O_M] = 1` iff `O ∩ (O_M + 𝔲(F))` contains a nonempty open subset of
  `O_M + 𝔲(F)` (`IsInducedFrom`).

Both are stated in the generality in which they make sense: `relConjClasses` for subgroups of any
group, `IsInducedFrom` for subsets of a topological additive monoid, with `𝔲` an explicit
parameter.

## Main results

* `mem_relConjClasses_mk`, `relConjClasses_conj`, `relConjClasses_eq_empty_iff`,
  `relConjClasses_self`: membership, invariance under `G`-conjugation of `x`, emptiness when no
  conjugate of `x` lies in `M`, and the single class when `M = G`.
* `IsInducedFrom.mono`, `IsInducedFrom.nonempty_inter`, `isInducedFrom_zero_iff`,
  `isInducedFrom_nilOrbit_zero_iff`: for `𝔲 = 0` and `M = G`, `[O : O'] = 1` iff `O = O'`.
* `isInducedFrom_image_iff`: `[O : O'] = 1` is transported by an additive homeomorphism.
-/

open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GSpinGGP

section RelConjClasses

variable {Γ : Type*} [Group Γ]

/-- **The set `X^M(x)`** (Waldspurger, arXiv 0904.0314, §2.3, p. 14; used in the proof of Thesis
Lemma 7.3.1): the `H`-conjugacy classes of elements of `H` that are conjugate to `x` by an
element of `G`.  Waldspurger fixes a set of representatives of these classes; sums over it of
class functions of `H` are sums over this set of classes. -/
def relConjClasses (H G : Subgroup Γ) (x : Γ) : Set (ConjClasses H) :=
  {c | ∃ h : H, ConjClasses.mk h = c ∧ ∃ g ∈ G, g * x * g⁻¹ = h}

variable {H G : Subgroup Γ} {x : Γ}

/-- The class of `h ∈ H` lies in `X^H(x)` iff `h` is `G`-conjugate to `x` (for `H ≤ G`). -/
theorem mem_relConjClasses_mk (hHG : H ≤ G) (h : H) :
    ConjClasses.mk h ∈ relConjClasses H G x ↔ ∃ g ∈ G, g * x * g⁻¹ = h := by
  refine ⟨fun ⟨h', hh', g, hg, hgx⟩ => ?_, fun ⟨g, hg, hgx⟩ => ⟨h, rfl, g, hg, hgx⟩⟩
  obtain ⟨k, hk⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hh')
  refine ⟨k * g, G.mul_mem (hHG k.2) hg, ?_⟩
  have := congrArg Subtype.val hk
  simp only [Subgroup.coe_mul, Subgroup.coe_inv] at this
  rw [← this, ← hgx]
  group

/-- `X^H(x)` only depends on the `G`-conjugacy class of `x`. -/
theorem relConjClasses_conj {k : Γ} (hk : k ∈ G) :
    relConjClasses H G (k * x * k⁻¹) = relConjClasses H G x := by
  ext c
  refine ⟨fun ⟨h, hh, g, hg, hgx⟩ => ⟨h, hh, g * k, G.mul_mem hg hk, ?_⟩,
    fun ⟨h, hh, g, hg, hgx⟩ => ⟨h, hh, g * k⁻¹, G.mul_mem hg (G.inv_mem hk), ?_⟩⟩
  · rw [← hgx]; group
  · rw [← hgx]; group

/-- `X^H(x)` is empty iff no `G`-conjugate of `x` lies in `H`. -/
theorem relConjClasses_eq_empty_iff :
    relConjClasses H G x = ∅ ↔ ∀ g ∈ G, g * x * g⁻¹ ∉ H := by
  refine ⟨fun h g hg hx => ?_, fun h => Set.eq_empty_of_forall_notMem fun c ⟨k, _, g, hg, hgx⟩ =>
    h g hg (hgx ▸ k.2)⟩
  have : ConjClasses.mk (⟨g * x * g⁻¹, hx⟩ : H) ∈ relConjClasses H G x := ⟨_, rfl, g, hg, rfl⟩
  rw [h] at this
  exact this

/-- For `H = G` and `x ∈ G`, `X^G(x)` is the single class of `x`. -/
theorem relConjClasses_self (hx : x ∈ G) :
    relConjClasses G G x = {ConjClasses.mk (⟨x, hx⟩ : G)} := by
  ext c
  refine ⟨fun ⟨h, hh, g, hg, hgx⟩ => ?_, fun hc => ⟨⟨x, hx⟩, hc.symm, 1, G.one_mem, by group⟩⟩
  rw [Set.mem_singleton_iff, ← hh, ConjClasses.mk_eq_mk_iff_isConj]
  refine isConj_iff.mpr ⟨⟨g, hg⟩⁻¹, Subtype.ext ?_⟩
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
  rw [← hgx]
  group

end RelConjClasses

section IsInducedFrom

variable {A : Type*} [TopologicalSpace A]

/-- **The induced-orbit condition `[O : O_M] = 1`** (Waldspurger, arXiv 0904.0314, §2.3,
pp. 14–15: "`O` est incluse dans l'orbite induite de `O_M`"; used in the proof of Thesis
Lemma 7.3.1): the intersection `O ∩ (O_M + 𝔲)` contains a nonempty open subset of `O_M + 𝔲`, for
the topology of `O_M + 𝔲` induced from `A`.  Here `O`, `O_M`, `𝔲` are arbitrary subsets; in the
source `O ∈ Nil(𝔤)`, `O_M ∈ Nil(𝔪)` and `𝔲` is the Lie algebra of the unipotent radical of a
parabolic `P = MU`.  The intended topology on `A = 𝔤(F)` is that of a finite-dimensional
`F`-vector space (the module topology, from the topology of `F`); for the discrete topology every
singleton is open and the condition degenerates to `O ∩ (O_M + 𝔲) ≠ ∅`. -/
def IsInducedFrom [Add A] (𝔲 O O' : Set A) : Prop :=
  ∃ U : Set A, IsOpen U ∧ (U ∩ (O' + 𝔲)).Nonempty ∧ U ∩ (O' + 𝔲) ⊆ O

variable {𝔲 O O₁ O' : Set A}

theorem IsInducedFrom.mono [Add A] (h : IsInducedFrom 𝔲 O O') (hO : O ⊆ O₁) :
    IsInducedFrom 𝔲 O₁ O' :=
  let ⟨U, hU, hne, hsub⟩ := h
  ⟨U, hU, hne, hsub.trans hO⟩

/-- An induced orbit meets `O_M + 𝔲`. -/
theorem IsInducedFrom.nonempty_inter [Add A] (h : IsInducedFrom 𝔲 O O') :
    (O ∩ (O' + 𝔲)).Nonempty :=
  let ⟨_, _, ⟨X, hXU, hX⟩, hsub⟩ := h
  ⟨X, hsub ⟨hXU, hX⟩, hX⟩

/-- `[φ O : φ O'] = 1` (for `φ 𝔲`) implies `[O : O'] = 1` (for `𝔲`), for a continuous additive
bijection `φ`. -/
theorem IsInducedFrom.of_image [AddCommMonoid A] (φ : A ≃+ A) (hφ : Continuous φ)
    (h : IsInducedFrom (φ '' 𝔲) (φ '' O) (φ '' O')) : IsInducedFrom 𝔲 O O' := by
  obtain ⟨U, hU, ⟨_, hZU, a, ha, b, hb, rfl⟩, hsub⟩ := h
  have himg : ∀ X, φ X ∈ φ '' O' + φ '' 𝔲 ↔ X ∈ O' + 𝔲 := fun X => by
    rw [← Set.image_add φ]
    exact φ.injective.mem_set_image
  refine ⟨φ ⁻¹' U, hU.preimage hφ, ?_, fun X ⟨hXU, hX⟩ => ?_⟩
  · obtain ⟨a, ha', rfl⟩ := ha
    obtain ⟨b, hb', rfl⟩ := hb
    exact ⟨a + b, by simpa using hZU, Set.add_mem_add ha' hb'⟩
  · obtain ⟨Y, hY, e⟩ := hsub ⟨hXU, (himg X).2 hX⟩
    exact φ.injective e ▸ hY

/-- **`[O : O'] = 1` is transported by an additive homeomorphism**: for a continuous additive
bijection `φ` with continuous inverse, `[φ O : φ O'] = 1` (for `φ 𝔲`) iff `[O : O'] = 1` (for
`𝔲`). -/
theorem isInducedFrom_image_iff [AddCommMonoid A] (φ : A ≃+ A) (hφ : Continuous φ)
    (hφ' : Continuous φ.symm) :
    IsInducedFrom (φ '' 𝔲) (φ '' O) (φ '' O') ↔ IsInducedFrom 𝔲 O O' := by
  refine ⟨IsInducedFrom.of_image φ hφ, fun h => IsInducedFrom.of_image φ.symm hφ' ?_⟩
  simpa only [← Set.image_comp, AddEquiv.symm_comp_self, Set.image_id] using h

/-- For `𝔲 = 0`: `[O : O'] = 1` iff `O ∩ O'` contains a nonempty open subset of `O'`. -/
theorem isInducedFrom_zero_iff [AddZeroClass A] :
    IsInducedFrom {0} O O' ↔ ∃ U : Set A, IsOpen U ∧ (U ∩ O').Nonempty ∧ U ∩ O' ⊆ O := by
  simp only [IsInducedFrom, Set.add_singleton, add_zero, Set.image_id']

theorem isInducedFrom_zero_self [AddZeroClass A] (h : O.Nonempty) : IsInducedFrom {0} O O :=
  isInducedFrom_zero_iff.mpr ⟨Set.univ, isOpen_univ, by simpa using h, Set.inter_subset_right⟩

/-- **Sanity check, `M = G`**: for `𝔲 = 0`, two nilpotent orbits `O, O' ∈ Nil(𝔤)` satisfy
`[O : O'] = 1` iff `O = O'`. -/
theorem isInducedFrom_nilOrbit_zero_iff {F : Type*} [NontriviallyNormedField F] [Ring A]
    [Algebra F A]
    {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A} (O O' : NilOrbit G 𝔤) :
    IsInducedFrom {0} (Subtype.val '' nilOrbitSet O) (Subtype.val '' nilOrbitSet O') ↔
      O = O' := by
  refine ⟨fun h => ?_, ?_⟩
  · have h' := h.nonempty_inter
    simp only [Set.add_singleton, add_zero, Set.image_id'] at h'
    obtain ⟨_, ⟨X, ⟨hn, hX⟩, rfl⟩, ⟨Y, ⟨hn', hY⟩, hXY⟩⟩ := h'
    rw [← hX, ← hY]
    congr 1
    exact Subtype.ext hXY.symm
  · rintro rfl
    refine isInducedFrom_zero_self ?_
    induction O using Quotient.inductionOn with
    | h X => exact ⟨X.1, ⟨⟨X.1, X.2.1⟩, ⟨X.2.2, rfl⟩, rfl⟩⟩

section Witness

variable {F : Type*} [NontriviallyNormedField F] [Ring A] [Algebra F A]
  {M : Subgroup Aˣ} {𝔪 : LieSubalgebra F A} {𝔲 O : Set A}

omit [TopologicalSpace A] in
/-- **One witness pins the inducing orbit.**  The hypothesis `hU` is the uniqueness step in the
proof of Waldspurger, arXiv 0904.0314, §2.3, Lemme (ii), p. 17 ("Soient `Y, Y′ ∈ m(F)`,
`N, N′ ∈ u(F)`, supposons que `Y + N` et `Y′ + N′` appartiennent à `O` … `Y` et `Y′` sont dans la
même orbite"), argued there via Borel subalgebras for a regular orbit `O` and quasi-split connected
`G`, `M`; it is taken as a hypothesis and not proved here.  If `Y₀ + N₀ ∈ O` with `Y₀` in the
orbit `O₀` and `N₀ ∈ 𝔲`, then every orbit `O'` of `𝔪` with `O ∩ (O' + 𝔲) ≠ ∅` is `O₀`. -/
theorem eq_of_inter_add_nonempty
    (hU : ∀ Y ∈ 𝔪, ∀ Y' ∈ 𝔪, ∀ N ∈ 𝔲, ∀ N' ∈ 𝔲, Y + N ∈ O → Y' + N' ∈ O →
      ∃ m ∈ M, (m : A) * Y * ((m⁻¹ : Aˣ) : A) = Y')
    {O₀ : NilOrbit M 𝔪} {Y₀ N₀ : A} (hY₀ : Y₀ ∈ Subtype.val '' nilOrbitSet O₀) (hN₀ : N₀ ∈ 𝔲)
    (hO₀ : Y₀ + N₀ ∈ O) {O' : NilOrbit M 𝔪}
    (h : (O ∩ (Subtype.val '' nilOrbitSet O' + 𝔲)).Nonempty) : O' = O₀ := by
  obtain ⟨-, hZ, Y', ⟨Y'', ⟨hn', rfl⟩, rfl⟩, N', hN', rfl⟩ := h
  obtain ⟨Y₁, ⟨hn₀, rfl⟩, rfl⟩ := hY₀
  obtain ⟨m, hm, hmY⟩ := hU _ Y''.property _ Y₁.property _ hN' _ hN₀ hZ hO₀
  exact Quotient.sound ⟨m, hm, hmY⟩

/-- **The induced-orbit indicator from one witness.**  The hypotheses `hE` and `hU` are taken
from Waldspurger, arXiv 0904.0314, §2.3, proof of Lemme (ii), p. 17, and are not proved here:
`hE` is the existence half of the sentence "Toute orbite nilpotente régulière `O` de `g(F)`
apparaît dans l'orbite induite d'une unique orbite nilpotente régulière `O_M` de `m(F)`" (some
regular orbit `O₁` of `𝔪` with `[O : O₁] = 1`), which is stated there; `hU` is the uniqueness
step, argued there via Borel subalgebras for quasi-split connected `G`, `M`
(`eq_of_inter_add_nonempty`).  Then for a witness `Y₀ + N₀ ∈ O` (`Y₀ ∈ O₀`, `N₀ ∈ 𝔲`): `O₀` is
regular and `[O : O'] = 1` iff `O' = O₀`.  The open sets in the definition of `[O : O']` enter only
through `hE`. -/
theorem isInducedFrom_iff_eq_of_witness
    (hE : ∃ O₁ ∈ NilReg M 𝔪, IsInducedFrom 𝔲 O (Subtype.val '' nilOrbitSet O₁))
    (hU : ∀ Y ∈ 𝔪, ∀ Y' ∈ 𝔪, ∀ N ∈ 𝔲, ∀ N' ∈ 𝔲, Y + N ∈ O → Y' + N' ∈ O →
      ∃ m ∈ M, (m : A) * Y * ((m⁻¹ : Aˣ) : A) = Y')
    {O₀ : NilOrbit M 𝔪} {Y₀ N₀ : A} (hY₀ : Y₀ ∈ Subtype.val '' nilOrbitSet O₀) (hN₀ : N₀ ∈ 𝔲)
    (hO₀ : Y₀ + N₀ ∈ O) :
    O₀ ∈ NilReg M 𝔪 ∧
      ∀ O' : NilOrbit M 𝔪, IsInducedFrom 𝔲 O (Subtype.val '' nilOrbitSet O') ↔ O' = O₀ := by
  obtain ⟨O₁, hO₁, hind⟩ := hE
  have h₁ : O₁ = O₀ := eq_of_inter_add_nonempty hU hY₀ hN₀ hO₀ hind.nonempty_inter
  refine ⟨h₁ ▸ hO₁, fun O' => ⟨fun h => ?_, fun h => h ▸ h₁ ▸ hind⟩⟩
  exact eq_of_inter_add_nonempty hU hY₀ hN₀ hO₀ h.nonempty_inter

end Witness

end IsInducedFrom

end GSpinGGP
