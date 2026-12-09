/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.IsotropicChain

/-!
# Flag stabilizers of block elements of an orthogonal sum

Let `V = M ⊕ N` be an orthogonal decomposition and `Z_•` an isotropic flag of `V` whose members
split, `Z_i = (Z_i ∩ M) ⊕ (Z_i ∩ N)`.  For `a, b ∈ GSpin(V)` with `P(a)` preserving `M` and
trivial on `N`, and `P(b)` trivial on `M` and preserving `N`, the element `a b` stabilizes the
flag (resp. lies in `K^× · N_Z`, `flagUnipSO`) iff `a` does so on the chain `Z_• ∩ M` and `b` on
the chain `Z_• ∩ N` (`mul_mem_flagStab_iff_of_block`, `mul_mem_flagUnipSO_iff_of_block`).
A chain inside the image of an isometric embedding `f : V₁ → V` is the image of a chain of `V₁`,
and the conditions transport along `f` (`mem_flagUnipSO_ofChain_comap_iff`).

This is the linear algebra behind the parabolic subgroups of the centralizer of a semisimple
element `x`: an `x`-stable isotropic flag splits along `V = V'_x ⊕ V''_x`
(`Submodule.eq_inf_ker_sup_inf_range`).
-/

noncomputable section

open Module

namespace GSpinGGP

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V}

/-- **The conditions of `K^× · N` along a chain** `Y_•` for an element `g`, with the
orthogonality condition read on the vectors of `S`: `P(g)` stabilizes every `Y_i`, acts trivially
on `Y_{i+1}/Y_i`, and `P(g) v - v ∈ Y_n` for `v ∈ S` orthogonal to `Y_n`. -/
def IsChainUnip (g : GSpin Q) (S : Submodule K V) {n : ℕ} (Y : Fin (n + 1) → Submodule K V) :
    Prop :=
  (∀ i, ∀ v ∈ Y i, specP Q g v ∈ Y i) ∧
    (∀ i : Fin n, ∀ v ∈ Y i.succ, specP Q g v - v ∈ Y i.castSucc) ∧
    (∀ v ∈ S, (∀ y ∈ Y (Fin.last n), bform Q v y = 0) → specP Q g v - v ∈ Y (Fin.last n))

section Block

variable {M N : Submodule K V} (hMN : IsCompl M N)

omit [Invertible (2 : K)] in
include hMN in
/-- A vector `m + n` (`m ∈ M`, `n ∈ N`) lies in a subspace that splits along `M ⊕ N` iff both
components do. -/
theorem add_mem_iff_of_split {Z : Submodule K V} (hZ : Z = (Z ⊓ M) ⊔ (Z ⊓ N)) {m n : V}
    (hm : m ∈ M) (hn : n ∈ N) : m + n ∈ Z ↔ m ∈ Z ∧ n ∈ Z := by
  refine ⟨fun h => ?_, fun h => add_mem h.1 h.2⟩
  rw [hZ] at h
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h
  have h1 : m - a ∈ M ⊓ N := ⟨sub_mem hm ha.2, by
    have : m - a = b - n := by rw [sub_eq_sub_iff_add_eq_add, ← hab, add_comm]
    rw [this]; exact sub_mem hb.2 hn⟩
  rw [hMN.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at h1
  subst h1
  have h2 : n = b := by
    have := hab; rw [add_right_inj] at this; exact this.symm
  exact ⟨ha.1, h2 ▸ hb.1⟩

omit [Invertible (2 : K)] in
include hMN in
theorem exists_add_of_isCompl (v : V) : ∃ m ∈ M, ∃ n ∈ N, v = m + n := by
  obtain ⟨m, hm, n, hn, h⟩ := Submodule.mem_sup.1 (hMN.sup_eq_top ▸ Submodule.mem_top (x := v))
  exact ⟨m, hm, n, hn, h.symm⟩

variable {a b : GSpin Q}
  (haM : ∀ v ∈ M, specP Q a v ∈ M) (haN : ∀ v ∈ N, specP Q a v = v)
  (hbM : ∀ v ∈ M, specP Q b v = v) (hbN : ∀ v ∈ N, specP Q b v ∈ N)

include hbM in
theorem specP_mul_of_mem_left {v : V} (hv : v ∈ M) : specP Q (a * b) v = specP Q a v := by
  rw [specP_mul_apply, hbM v hv]

include haN hbN in
theorem specP_mul_of_mem_right {v : V} (hv : v ∈ N) : specP Q (a * b) v = specP Q b v := by
  rw [specP_mul_apply, haN _ (hbN v hv)]

variable [FiniteDimensional K V]

include hMN haM haN hbM hbN in
/-- **Stabilizer of a split flag, block form.** -/
theorem mul_mem_flagStab_iff_of_block {Fl : IsotropicFlag Q}
    (hsplit : ∀ i, Fl.sub i = (Fl.sub i ⊓ M) ⊔ (Fl.sub i ⊓ N)) :
    a * b ∈ flagStab Fl ↔ (∀ i, ∀ v ∈ Fl.sub i ⊓ M, specP Q a v ∈ Fl.sub i ⊓ M) ∧
      (∀ i, ∀ v ∈ Fl.sub i ⊓ N, specP Q b v ∈ Fl.sub i ⊓ N) := by
  rw [mem_flagStab_iff]
  constructor
  · intro h
    refine ⟨fun i v hv => ⟨?_, haM v hv.2⟩, fun i v hv => ⟨?_, hbN v hv.2⟩⟩
    · rw [← specP_mul_of_mem_left hbM hv.2]; exact h i v hv.1
    · rw [← specP_mul_of_mem_right haN hbN hv.2]; exact h i v hv.1
  · rintro ⟨hA, hB⟩ i v hv
    obtain ⟨m, hm, n, hn, rfl⟩ := exists_add_of_isCompl hMN v
    obtain ⟨hmZ, hnZ⟩ := (add_mem_iff_of_split hMN (hsplit i) hm hn).1 hv
    rw [map_add, specP_mul_of_mem_left hbM hm, specP_mul_of_mem_right haN hbN hn]
    exact add_mem (hA i m ⟨hmZ, hm⟩).1 (hB i n ⟨hnZ, hn⟩).1

include hMN haM haN hbM hbN in
/-- **`K^× · N` of a split flag, block form**, for `M ⊥ N`. -/
theorem mul_mem_flagUnipSO_iff_of_block (horth : ∀ u ∈ M, ∀ w ∈ N, bform Q u w = 0)
    {Fl : IsotropicFlag Q} (hsplit : ∀ i, Fl.sub i = (Fl.sub i ⊓ M) ⊔ (Fl.sub i ⊓ N)) :
    a * b ∈ flagUnipSO Fl ↔ IsChainUnip a M (fun i => Fl.sub i ⊓ M) ∧
      IsChainUnip b N (fun i => Fl.sub i ⊓ N) := by
  have hsym : ∀ u w : V, bform Q u w = bform Q w u := bform_comm Q
  change (a * b ∈ flagStab Fl ∧ _ ∧ _) ↔ _
  rw [mul_mem_flagStab_iff_of_block hMN haM haN hbM hbN hsplit]
  -- `P(a)v - v ∈ M` on `M`, `P(b)v - v ∈ N` on `N`
  have hdM : ∀ v ∈ M, specP Q a v - v ∈ M := fun v hv => sub_mem (haM v hv) hv
  have hdN : ∀ v ∈ N, specP Q b v - v ∈ N := fun v hv => sub_mem (hbN v hv) hv
  constructor
  · rintro ⟨⟨hA, hB⟩, hgr, hor⟩
    refine ⟨⟨hA, fun i v hv => ⟨?_, hdM v hv.2⟩, fun v hv hvo => ⟨?_, hdM v hv⟩⟩,
      ⟨hB, fun i v hv => ⟨?_, hdN v hv.2⟩, fun v hv hvo => ⟨?_, hdN v hv⟩⟩⟩
    · rw [← specP_mul_of_mem_left hbM hv.2]; exact hgr i v hv.1
    · rw [← specP_mul_of_mem_left hbM hv]
      refine hor v fun y hy => ?_
      obtain ⟨m, hm, n, hn, rfl⟩ := exists_add_of_isCompl hMN y
      obtain ⟨hmZ, -⟩ := (add_mem_iff_of_split hMN (hsplit _) hm hn).1 hy
      change bform Q (m + n) v = 0
      rw [map_add, LinearMap.add_apply, hsym m, hsym n, hvo m ⟨hmZ, hm⟩, horth v hv n hn,
        add_zero]
    · rw [← specP_mul_of_mem_right haN hbN hv.2]; exact hgr i v hv.1
    · rw [← specP_mul_of_mem_right haN hbN hv]
      refine hor v fun y hy => ?_
      obtain ⟨m, hm, n, hn, rfl⟩ := exists_add_of_isCompl hMN y
      obtain ⟨-, hnZ⟩ := (add_mem_iff_of_split hMN (hsplit _) hm hn).1 hy
      change bform Q (m + n) v = 0
      rw [map_add, LinearMap.add_apply, hsym m, hsym n, hvo n ⟨hnZ, hn⟩, hsym v,
        horth m hm v hv, zero_add]
  · rintro ⟨⟨hA, hgA, hoA⟩, ⟨hB, hgB, hoB⟩⟩
    refine ⟨⟨hA, hB⟩, fun i v hv => ?_, fun v hv => ?_⟩
    · obtain ⟨m, hm, n, hn, rfl⟩ := exists_add_of_isCompl hMN v
      obtain ⟨hmZ, hnZ⟩ := (add_mem_iff_of_split hMN (hsplit _) hm hn).1 hv
      rw [map_add, specP_mul_of_mem_left hbM hm, specP_mul_of_mem_right haN hbN hn,
        add_sub_add_comm]
      exact add_mem (hgA i m ⟨hmZ, hm⟩).1 (hgB i n ⟨hnZ, hn⟩).1
    · obtain ⟨m, hm, n, hn, rfl⟩ := exists_add_of_isCompl hMN v
      have hvo : ∀ y ∈ Fl.top, bform Q y (m + n) = 0 := fun y hy => hv y hy
      rw [map_add, specP_mul_of_mem_left hbM hm, specP_mul_of_mem_right haN hbN hn,
        add_sub_add_comm]
      refine add_mem (hoA m hm fun y hy => ?_).1 (hoB n hn fun y hy => ?_).1
      · have := hvo y hy.1
        rw [map_add, horth y hy.2 n hn, add_zero] at this
        rw [hsym]; exact this
      · have := hvo y hy.1
        rw [map_add, hsym y m, horth m hm y hy.2, zero_add] at this
        rw [hsym]; exact this

include hMN hbM hbN in
/-- **Stabilizer of a split flag for an element trivial on `M`.** -/
theorem mem_flagStab_iff_of_fixes {Fl : IsotropicFlag Q}
    (hsplit : ∀ i, Fl.sub i = (Fl.sub i ⊓ M) ⊔ (Fl.sub i ⊓ N)) :
    b ∈ flagStab Fl ↔ ∀ i, ∀ v ∈ Fl.sub i ⊓ N, specP Q b v ∈ Fl.sub i ⊓ N := by
  have h := mul_mem_flagStab_iff_of_block hMN (a := 1) (b := b) (fun v hv => by simpa using hv)
    (fun v _ => by simp) hbM hbN hsplit
  rw [one_mul] at h
  rw [h]
  exact and_iff_right fun i v hv => by simpa using hv

include hMN hbM hbN in
/-- **`K^× · N` of a split flag for an element trivial on `M`.** -/
theorem mem_flagUnipSO_iff_of_fixes (horth : ∀ u ∈ M, ∀ w ∈ N, bform Q u w = 0)
    {Fl : IsotropicFlag Q} (hsplit : ∀ i, Fl.sub i = (Fl.sub i ⊓ M) ⊔ (Fl.sub i ⊓ N)) :
    b ∈ flagUnipSO Fl ↔ IsChainUnip b N (fun i => Fl.sub i ⊓ N) := by
  have h := mul_mem_flagUnipSO_iff_of_block hMN (a := 1) (b := b)
    (fun v hv => by simpa using hv) (fun v _ => by simp) hbM hbN horth hsplit
  rw [one_mul] at h
  rw [h]
  refine and_iff_right ⟨fun i v hv => by simpa using hv, fun i v _ => by simp,
    fun v _ _ => by simp⟩

omit [FiniteDimensional K V] in
include hMN hbM in
/-- For an element trivial on `M` and a chain inside `N`, the orthogonality condition may be read
on any `S ⊇ N`. -/
theorem isChainUnip_iff_of_fixes (horth : ∀ u ∈ M, ∀ w ∈ N, bform Q u w = 0) {n : ℕ}
    {Y : Fin (n + 1) → Submodule K V} (hYN : ∀ i, Y i ≤ N) {S : Submodule K V} (hNS : N ≤ S) :
    IsChainUnip b S Y ↔ IsChainUnip b N Y := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h v hv hvo => h v (hNS hv) hvo,
    fun h v _ hvo => ?_⟩
  obtain ⟨m, hm, n', hn', rfl⟩ := exists_add_of_isCompl hMN v
  have hn'o : ∀ y ∈ Y (Fin.last n), bform Q n' y = 0 := fun y hy => by
    have := hvo y hy
    rwa [map_add, LinearMap.add_apply, horth m hm y (hYN _ hy), zero_add] at this
  rw [map_add, hbM m hm, add_sub_add_left_eq_sub]
  exact h n' hn' hn'o

end Block

section Transport

variable {V₁ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
  {Q₁ : QuadraticForm K V₁} (f : Q₁ →qᵢ Q) (hf : Function.Injective f)
  {n : ℕ} {Y : Fin (n + 1) → Submodule K V} (hY : Monotone Y) (hY0 : Y 0 = ⊥)
  (hYiso : ∀ i, IsTotallyIsotropic Q (Y i))

omit [Invertible (2 : K)] [FiniteDimensional K V₁] in
theorem comap_isometry_bot (hf : Function.Injective f) :
    (⊥ : Submodule K V).comap f.toLinearMap = ⊥ := by
  rw [Submodule.comap_bot]
  exact LinearMap.ker_eq_bot.2 hf

omit [Invertible (2 : K)] [FiniteDimensional K V₁] in
theorem monotone_comap_isometry (hY : Monotone Y) :
    Monotone fun i => (Y i).comap f.toLinearMap :=
  fun _ _ h => Submodule.comap_mono (hY h)

omit [Invertible (2 : K)] [FiniteDimensional K V₁] in
theorem isTotallyIsotropic_comap_isometry (hYiso : ∀ i, IsTotallyIsotropic Q (Y i))
    (i : Fin (n + 1)) : IsTotallyIsotropic Q₁ ((Y i).comap f.toLinearMap) := fun w hw => by
  rw [← QuadraticMap.Isometry.map_app f w]; exact hYiso i _ hw

/-- **The flag `f⁻¹(Y_•)` of `V₁`**, for a chain `Y_•` of totally isotropic subspaces of `V`. -/
def comapChainFlag (hf : Function.Injective f) (hY : Monotone Y) (hY0 : Y 0 = ⊥)
    (hYiso : ∀ i, IsTotallyIsotropic Q (Y i)) : IsotropicFlag Q₁ :=
  IsotropicFlag.ofChain (monotone_comap_isometry f hY)
    (by simp only [hY0]; exact comap_isometry_bot f hf)
    (isTotallyIsotropic_comap_isometry f hYiso)

variable {f} {g₁ : GSpin Q₁} {g : GSpin Q}

/-- **Transport of `K^× · N` along an isometric embedding**: `g₁ ∈ K^× · N_{f⁻¹(Y_•)}` iff `g`
satisfies the conditions of the chain `Y_•` (on vectors of the image of `f`), when
`P(g) f = f P(g₁)`. -/
theorem mem_flagUnipSO_comapChainFlag_iff (hc : ∀ w, specP Q g (f w) = f (specP Q₁ g₁ w))
    (hYf : ∀ i, Y i ≤ LinearMap.range f.toLinearMap) :
    g₁ ∈ flagUnipSO (comapChainFlag f hf hY hY0 hYiso) ↔
      IsChainUnip g (LinearMap.range f.toLinearMap) Y := by
  have hsym : ∀ u w : V, bform Q u w = bform Q w u := bform_comm Q
  rw [comapChainFlag, IsotropicFlag.mem_flagUnipSO_ofChain_iff]
  -- membership in `Y_i` of a vector of the image of `f`
  have hmem : ∀ i w, f w ∈ Y i ↔ w ∈ (Y i).comap f.toLinearMap := fun _ _ => Iff.rfl
  have hsub : ∀ w, specP Q g (f w) - f w = f (specP Q₁ g₁ w - w) := fun w => by
    rw [hc, map_sub]
  constructor
  · rintro ⟨hst, hgr, hor⟩
    refine ⟨fun i v hv => ?_, fun i v hv => ?_, fun v hv hvo => ?_⟩
    · obtain ⟨w, rfl⟩ := hYf i hv
      erw [hc]; exact hst i w hv
    · obtain ⟨w, rfl⟩ := hYf _ hv
      erw [hsub]; exact hgr i w hv
    · obtain ⟨w, rfl⟩ := hv
      erw [hsub]
      refine hor w fun w' hw' => ?_
      change bform Q₁ w' w = 0
      rw [← bform_isometry f, hsym]; exact hvo _ hw'
  · rintro ⟨hst, hgr, hor⟩
    refine ⟨fun i w hw => ?_, fun i w hw => ?_, fun w hw => ?_⟩
    · change f _ ∈ Y i; rw [← hc]; exact hst i _ hw
    · change f _ ∈ Y i.castSucc; rw [← hsub]; exact hgr i _ hw
    · change f _ ∈ Y (Fin.last n)
      rw [← hsub]
      refine hor _ ⟨w, rfl⟩ fun y hy => ?_
      obtain ⟨w', rfl⟩ := hYf _ hy
      erw [bform_isometry f, bform_comm]
      exact hw w' hy

/-- **Transport of the stabilizer along an isometric embedding.** -/
theorem mem_flagStab_comapChainFlag_iff (hc : ∀ w, specP Q g (f w) = f (specP Q₁ g₁ w))
    (hYf : ∀ i, Y i ≤ LinearMap.range f.toLinearMap) :
    g₁ ∈ flagStab (comapChainFlag f hf hY hY0 hYiso) ↔ ∀ i, ∀ v ∈ Y i, specP Q g v ∈ Y i := by
  rw [comapChainFlag, IsotropicFlag.mem_flagStab_ofChain_iff]
  constructor
  · intro h i v hv
    obtain ⟨w, rfl⟩ := hYf i hv
    erw [hc]; exact h i w hv
  · intro h i w hw
    change f _ ∈ Y i; rw [← hc]; exact h i _ hw

end Transport

end GSpinGGP
