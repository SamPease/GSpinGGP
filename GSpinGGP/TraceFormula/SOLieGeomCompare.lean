/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.SOLieCThetaTensor
import GSpinGGP.TraceFormula.LuoClass
import GSpinGGP.GGP.GammaClassFinite
import GSpinGGP.Foundations.SoProdCharpoly

/-!
# Luo's tori `𝒯` and Waldspurger's tori `𝒯`

Luo (arXiv:2009.13947v1, §7.1) sums `m^Lie_geom` over the `H̄(F)`-conjugacy classes of the tori
`H''_X = (T_X, T_X ⊕ 1)`, `X ∈ Γ^Lie(Ḡ, H̄)` (`GammaClass`); Waldspurger 2010 (Compositio 146,
§7.3, p. 1213, and §7.9, p. 1219) sums `I(θ, f)` over the `H(F)`-conjugacy classes of the tori
`T_Y` of `SO(W)` satisfying conditions (1)–(4) of §7.3 (`W1Class`).  This file compares the two
index sets.

* `LuoDatum.torusConj_iff`: `H̄(F) = SO(W) ⋉ N` conjugates diagonal tori through its `SO(W)`-part
  only, so `H̄(F)`-conjugacy of Luo's tori is `SO(W)(F)`-conjugacy of their `W`-parts.
* `LuoDatum.isW1Elt_iff`: `X ∈ Γ^Lie(Ḡ, H̄)` with condition (4) is exactly Waldspurger's
  `IsW1Elt`.
* `LuoDatum.exists_w1Class_embedding`: `T ↦ (T, T ⊕ 1)` induces an injection
  `W1Class → GammaClass` whose image consists of the classes of tori satisfying condition (4),
  with `|W(H̄, (T, T ⊕ 1))| = |W(H, T)|`.
* `LuoDatum.finite_gammaClass`, `LuoDatum.finite_w1Class`: both index sets are finite (from
  `finite_gammaClass` for the general spin datum `L.toGGP`).
* `LuoDatum.weylDiscLie_lie_diagLie`, `LuoDatum.sqrt_weylDiscLie_mul_delta_rpow`: at
  `X = (Y, Y ⊕ 0)`, `D^Ḡ(X) = D^{SO(W)}(Y)² Δ(Y)^{2r+1}`, so
  `D^Ḡ(X)^{1/2} Δ(X)^{s − 1/2} = D^{SO(W)}(Y) Δ(Y)^r Δ(Y)^s`.
-/

noncomputable section

open Module

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (L : LuoDatum F)

/-! ## `H̄(F)`-conjugacy of diagonal tori -/

section Conj

theorem diagU_mem_HbarU {g : (Module.End F L.W)ˣ} (hg : g ∈ SOu L.QW) : L.diagU g ∈ L.HbarU :=
  L.mem_HbarU_iff.mpr ⟨g, hg, 1, L.NsetSub.one_mem, by simp⟩

/-- **Conjugating a diagonal subgroup by `H̄(F)` only uses the `SO(W)`-part**: if
`h = (g, (g ⊕ 1) n) ∈ H̄` conjugates a subgroup `S ⊆ (End W)ˣ`, embedded diagonally, into the
diagonal, then it acts on it as `(g, g ⊕ 1)` (`diagU_mul_inrU_conj_diagU_eq_iff`). -/
theorem map_diagU_map_conj_eq {S S' : Subgroup (Module.End F L.W)ˣ} {h : L.Ambˣ}
    (hh : h ∈ L.HbarU) (hS : S'.map L.diagU = (S.map L.diagU).map (MulAut.conj h).toMonoidHom) :
    ∃ g ∈ SOu L.QW, S' = S.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨g, hg, n, -, rfl⟩ := L.mem_HbarU_iff.mp hh
  refine ⟨g, hg, ?_⟩
  have key : ∀ t : (Module.End F L.W)ˣ, t ∈ S →
      ∃ s ∈ S', (L.diagU g * L.inrU n) * L.diagU t * (L.diagU g * L.inrU n)⁻¹ = L.diagU s := by
    intro t ht
    have hmem : (L.diagU g * L.inrU n) * L.diagU t * (L.diagU g * L.inrU n)⁻¹ ∈
        S'.map L.diagU := by
      rw [hS]
      exact ⟨L.diagU t, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨s, hs, hse⟩ := hmem
    exact ⟨s, hs, hse.symm⟩
  have hinj : Function.Injective L.diagU := fun a b hab => by
    simpa using congrArg L.unitFst hab
  apply le_antisymm
  · intro s hs
    have hmem : L.diagU s ∈ (S.map L.diagU).map (MulAut.conj (L.diagU g * L.inrU n)).toMonoidHom :=
      hS ▸ ⟨s, hs, rfl⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, hts⟩ := hmem
    obtain ⟨s', hs', hs'e⟩ := key t ht
    have h1 := ((L.diagU_mul_inrU_conj_diagU_eq_iff g t s' n).mp hs'e).1
    have : s' = s := hinj (by
      rw [← hs'e, ← hts]
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply])
    subst this
    exact ⟨t, ht, by simpa [MulAut.conj_apply] using h1⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s', hs', hs'e⟩ := key t ht
    have h1 := ((L.diagU_mul_inrU_conj_diagU_eq_iff g t s' n).mp hs'e).1
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [h1]
    exact hs'

theorem map_conj_map_diagU (S : Subgroup (Module.End F L.W)ˣ) (g : (Module.End F L.W)ˣ) :
    (S.map (MulAut.conj g).toMonoidHom).map L.diagU =
      (S.map L.diagU).map (MulAut.conj (L.diagU g)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1

/-- **`H̄(F)`-conjugacy of Luo's tori is conjugacy by `(g, g ⊕ 1)`, `g ∈ SO(W)(F)`**: the
conjugating `(g, (g ⊕ 1) n) ∈ H̄` may be replaced by `(g, g ⊕ 1)`. -/
theorem torusConj_iff {T T' : L.GammaTorus} :
    L.TorusConj T T' ↔ ∃ g ∈ SOu L.QW, T'.1 = T.1.map (MulAut.conj (L.diagU g)).toMonoidHom := by
  constructor
  · rintro ⟨h, hh, he⟩
    obtain ⟨X, -, hX⟩ := T.2
    obtain ⟨X', -, hX'⟩ := T'.2
    obtain ⟨g, hg, hgS⟩ := L.map_diagU_map_conj_eq (S := L.torusW X) (S' := L.torusW X') hh
      (by change L.torusOf X' = (L.torusOf X).map _; rw [hX, hX', he])
    refine ⟨g, hg, ?_⟩
    rw [← hX, ← hX']
    change (L.torusW X').map L.diagU = ((L.torusW X).map L.diagU).map _
    rw [hgS, map_conj_map_diagU]
  · rintro ⟨g, hg, he⟩
    exact ⟨L.diagU g, L.diagU_mem_HbarU hg, he⟩

end Conj


/-! ## Luo's tori with condition (4) are Waldspurger's -/

section Tori

/-- `g ↦ (g, g ⊕ 1)` as a map of `End W` into `End W × End V`, continuous (affine). -/
theorem continuous_pair_extGrp :
    Continuous (fun A : L.EndW => (L.pair (L.asW A) (L.extGrp (L.asW A)) : L.Amb)) := by
  let ℓ : L.EndW →ₗ[F] L.Amb :=
    { toFun := fun A => L.pair (L.asW A) (L.extLie (L.asW A))
      map_add' := fun A B => Prod.ext rfl (map_add L.extLie (L.asW A) (L.asW B))
      map_smul' := fun c A => Prod.ext rfl (map_smul L.extLie c (L.asW A)) }
  have e : (fun A : L.EndW => (L.pair (L.asW A) (L.extGrp (L.asW A)) : L.Amb)) =
      fun A => ℓ A + L.pair 0 (L.extGrp 0) := by
    funext A
    refine Prod.ext (by change L.asW A = L.asW A + 0; rw [add_zero]) (LinearMap.ext fun v => ?_)
    change L.extGrp (L.asW A) v = L.extLie (L.asW A) v + L.extGrp 0 v
    simp [extGrp_apply, extLie_apply]
  rw [e]
  exact (IsModuleTopology.continuous_of_linearMap ℓ).add continuous_const

/-- `g ↦ (g, g ⊕ 1)` is continuous on `GL(W)`. -/
theorem continuous_diagU : Continuous (fun g : L.EndWˣ => L.diagU g) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact (L.continuous_pair_extGrp).comp Units.continuous_val
  · have : (fun g : L.EndWˣ => (((L.diagU g)⁻¹ : L.Ambˣ) : L.Amb)) =
        (fun A : L.EndW => (L.pair (L.asW A) (L.extGrp (L.asW A)) : L.Amb)) ∘
          (fun g : L.EndWˣ => ((g⁻¹ : L.EndWˣ) : L.EndW)) := by
      funext g
      exact (congrArg Units.val (map_inv L.diagU g)).symm
    rw [this]
    exact (L.continuous_pair_extGrp).comp Units.continuous_coe_inv

/-- The projection `(End W × End V)ˣ → GL(W)` is continuous. -/
theorem continuous_unitFst : Continuous (fun u : L.Ambˣ => (L.unitFst u : L.EndWˣ)) :=
  Units.continuous_iff.mpr ⟨L.continuous_fstA.comp Units.continuous_val,
    L.continuous_fstA.comp Units.continuous_coe_inv⟩

theorem diagU_injective : Function.Injective L.diagU := fun a b hab => by
  simpa using congrArg L.unitFst hab

/-- `T_X(F)` is compact iff its diagonal image `(T_X, T_X ⊕ 1) = H''_X` is. -/
theorem compactSpace_torusOf_iff (X : L.EndW) :
    CompactSpace ↥(L.torusOf (L.asW X)) ↔ CompactSpace ↥(L.torusH X) := by
  refine (isCompact_iff_compactSpace (s := (L.torusOf (L.asW X) : Set L.Ambˣ))).symm.trans
    (Iff.trans ?_ (isCompact_iff_compactSpace (s := (L.torusH X : Set L.EndWˣ))))
  have e1 : (L.torusOf (L.asW X) : Set L.Ambˣ) =
      (fun g : L.EndWˣ => L.diagU g) '' (L.torusH X : Set L.EndWˣ) :=
    Subgroup.coe_map L.diagU (L.torusW (L.asW X))
  have e2 : (L.torusH X : Set L.EndWˣ) =
      (fun u : L.Ambˣ => (L.unitFst u : L.EndWˣ)) '' (L.torusOf (L.asW X) : Set L.Ambˣ) := by
    rw [e1, Set.image_image]
    refine (Set.image_id' _).symm.trans (Set.image_congr fun t _ => ?_)
    exact (L.unitFst_diagU t).symm
  constructor
  · intro h
    rw [e2]
    exact h.image L.continuous_unitFst
  · intro h
    rw [e1]
    exact h.image L.continuous_diagU

/-- `H''_X(F)` is commutative iff `T_X(F)` is. -/
theorem commute_torusOf_iff (X : L.EndW) :
    (∀ a ∈ L.torusOf (L.asW X), ∀ b ∈ L.torusOf (L.asW X), Commute a b) ↔
      (∀ a ∈ L.torusH X, ∀ b ∈ L.torusH X, Commute a b) := by
  constructor
  · intro h a ha b hb
    have := h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact L.diagU_injective ((map_mul L.diagU a b).trans
      (this.eq.trans (map_mul L.diagU b a).symm))
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ((h a ha b hb).map L.diagU)

/-- **Luo's `Γ^Lie(Ḡ, H̄)` with condition (4) is Waldspurger's `𝒯`** (Luo §7.1; Waldspurger 2010
§7.3, p. 1213): `X ∈ so(W)` semisimple with `H''_X` a commutative compact torus satisfies
condition (4) iff `IsW1Elt X`. -/
theorem isW1Elt_iff (X : L.EndW) :
    L.IsW1Elt X ↔ L.IsGammaElt (L.asW X) ∧ L.Cond4 X :=
  ⟨fun h => ⟨⟨h.1, h.2.1, (L.commute_torusOf_iff X).mpr h.2.2.1,
      (L.compactSpace_torusOf_iff X).mpr h.2.2.2.1⟩, h.2.2.2.2⟩,
    fun h => ⟨h.1.1, h.1.2.1, (L.commute_torusOf_iff X).mp h.1.2.2.1,
      (L.compactSpace_torusOf_iff X).mp h.1.2.2.2, h.2⟩⟩

end Tori


/-! ## The class map `W1Class → GammaClass` -/

section Classes

theorem torusH_le_SOW (Y : L.EndW) : L.torusH Y ≤ L.SOW := fun _ h => h.1

/-- **`|W(H̄, (T, T ⊕ 1))| = |W(H, T)|`** (Luo §7.1; Waldspurger 2010 §7.3, p. 1213):
`weylCardOf_map_diagU`. -/
theorem weylCardOf_map_diagU_W1 (T : L.W1Torus) :
    L.weylCardOf (T.1.map L.diagU) = L.weylW1 T.1 := by
  obtain ⟨_, Y, -, rfl⟩ := T
  have h := L.weylCardOf_map_diagU ((L.torusH Y).subgroupOf L.SOW)
  have e : ((L.torusH Y).subgroupOf L.SOW).map (L.diagU.comp (SOu L.QW).subtype) =
      (L.torusH Y).map L.diagU := by
    refine (Subgroup.map_map _ _ _).symm.trans ?_
    exact congrArg (Subgroup.map L.diagU)
      ((Subgroup.subgroupOf_map_subtype _ _).trans (inf_eq_left.mpr (L.torusH_le_SOW Y)))
  rw [e] at h
  exact h

/-- **Waldspurger's tori embed in Luo's** (Luo §7.1; Waldspurger 2010 §7.3, p. 1213, and §7.9,
p. 1219): `T ↦ (T, T ⊕ 1)` induces an injection `ι` from the `SO(W)(F)`-conjugacy classes of
`𝒯_W1` to the `H̄(F)`-conjugacy classes of Luo's `𝒯`, with
* the chosen representative of `ι c` conjugate to `(T, T ⊕ 1)`, `T` the representative of `c`,
  by some `(g, g ⊕ 1)`, `g ∈ SO(W)(F)`;
* `|W(H̄, ·)|` of the representative of `ι c` equal to `|W(H, T)|`;
* every class off the image made of tori `H''_X` with `X` failing condition (4). -/
theorem exists_w1Class_embedding :
    ∃ ι : L.W1Class → L.GammaClass, Function.Injective ι ∧
      (∀ c, ∃ g ∈ SOu L.QW,
        (Quot.out (ι c)).1 =
          ((Quot.out c).1.map L.diagU).map (MulAut.conj (L.diagU g)).toMonoidHom) ∧
      (∀ c, L.weylCardOf (Quot.out (ι c)).1 = L.weylW1 (Quot.out c).1) ∧
      ∀ c, c ∉ Set.range ι → ∀ X : L.EndW, L.IsGammaElt (L.asW X) →
        L.torusOf (L.asW X) = (Quot.out c).1 → ¬ L.Cond4 X := by
  have hL := L.torusConj_equivalence
  let Φ : L.W1Torus → L.GammaTorus := fun T =>
    ⟨T.1.map L.diagU, by
      obtain ⟨Y, hY, hYT⟩ := T.2
      exact ⟨L.asW Y, ((L.isW1Elt_iff Y).mp hY).1, by rw [← hYT]; rfl⟩⟩
  have hΦ : ∀ T T', L.W1TorusConj T T' → L.TorusConj (Φ T) (Φ T') := by
    rintro T T' ⟨g, hg, he⟩
    refine L.torusConj_iff.mpr ⟨g, hg, ?_⟩
    change T'.1.map L.diagU = (T.1.map L.diagU).map _
    rw [he]
    exact L.map_conj_map_diagU T.1 g
  let ι : L.W1Class → L.GammaClass := Quot.map Φ hΦ
  have hout : ∀ c, L.TorusConj (Φ (Quot.out c)) (Quot.out (ι c)) := by
    intro c
    have h1 : Quot.mk L.TorusConj (Φ (Quot.out c)) = Quot.mk _ (Quot.out (ι c)) :=
      (congrArg ι (Quot.out_eq c)).trans (Quot.out_eq (ι c)).symm
    exact hL.eqvGen_iff.1 (Quot.eqvGen_exact h1)
  refine ⟨ι, fun c₁ c₂ h => ?_, fun c => ?_, fun c => ?_, fun c hc X hX hXc h4 => ?_⟩
  · induction c₁ using Quot.ind with | mk T₁ => ?_
    induction c₂ using Quot.ind with | mk T₂ => ?_
    have h' := hL.eqvGen_iff.1 (Quot.eqvGen_exact h)
    obtain ⟨g, hg, he⟩ := L.torusConj_iff.mp h'
    refine Quot.sound ⟨g, hg, ?_⟩
    have he' : T₂.1.map L.diagU = (T₁.1.map (MulAut.conj g).toMonoidHom).map L.diagU :=
      he.trans (L.map_conj_map_diagU T₁.1 g).symm
    exact Subgroup.map_injective L.diagU_injective he'
  · obtain ⟨g, hg, he⟩ := L.torusConj_iff.mp (hout c)
    exact ⟨g, hg, he⟩
  · rw [L.weylCardOf_eq_of_torusConj (hout c)]
    exact L.weylCardOf_map_diagU_W1 (Quot.out c)
  · apply hc
    have hW1 : L.IsW1Elt X := (L.isW1Elt_iff X).mpr ⟨hX, h4⟩
    refine ⟨Quot.mk _ ⟨L.torusH X, X, hW1, rfl⟩, ?_⟩
    change Quot.mk _ (Φ ⟨L.torusH X, X, hW1, rfl⟩) = c
    rw [← Quot.out_eq c]
    congr 1
    exact Subtype.ext hXc

/-! `L.toGGP.luoOf` has the `W`-data of `L` (only `D ⊕ Z` is rebased). -/

theorem toGGP_luoOf_diagU : L.toGGP.luoOf.diagU = L.diagU := by
  unfold LuoDatum.diagU LuoDatum.extGrp; rfl

theorem toGGP_luoOf_torusW (X : Module.End F L.W) : L.toGGP.luoOf.torusW X = L.torusW X := by
  unfold LuoDatum.torusW; rfl

theorem toGGP_luoOf_torusOf (X : Module.End F L.W) :
    L.toGGP.luoOf.torusOf X = L.torusOf X := by
  unfold LuoDatum.torusOf; rw [toGGP_luoOf_torusW, toGGP_luoOf_diagU]; rfl

theorem toGGP_luoOf_isGammaElt_iff (X : Module.End F L.W) :
    L.toGGP.luoOf.IsGammaElt X ↔ L.IsGammaElt X := by
  unfold LuoDatum.IsGammaElt; rw [toGGP_luoOf_torusOf]; rfl

/-- **Luo's index set is finite** (Luo §7.1): the classes of `Γ(G,H)` for the general spin datum
`L.toGGP` are finitely many (`finite_gammaClass`), and `t ↦ (P(t), P(t) ⊕ 1)` maps them onto
Luo's classes (`exists_luo_isGammaElt_torusOf_eq`, `exists_isGammaElt_torusOf_eq_of_luo`), with
`H̄(F)`-conjugacy reduced to its `SO(W)`-part (`map_diagU_map_conj_eq`), which does not depend on
`D ⊕ Z`. -/
theorem finite_gammaClass : Finite L.GammaClass := by
  have hex : ∀ T : L.toGGP.GammaTorus, ∃ X : Module.End F L.W, L.IsGammaElt X ∧
      L.torusOf X = T.1.map (L.toGGP.toGbarU.comp L.toGGP.diag) := by
    rintro ⟨_, x, hx, rfl⟩
    obtain ⟨X, hX, hXe⟩ := L.toGGP.exists_luo_isGammaElt_torusOf_eq hx
    exact ⟨X, (L.toGGP_luoOf_isGammaElt_iff X).1 hX, (L.toGGP_luoOf_torusOf X).symm.trans hXe⟩
  let φ : L.toGGP.GammaTorus → L.GammaTorus := fun T =>
    ⟨L.torusOf (Classical.choose (hex T)), Classical.choose (hex T),
      (Classical.choose_spec (hex T)).1, rfl⟩
  have hφ : ∀ T T', L.toGGP.TorusConj T T' → L.TorusConj (φ T) (φ T') := by
    intro T T' h
    obtain ⟨h', hh', he⟩ := L.toGGP.exists_conj_map_of_torusConj h
    have e1 := (Classical.choose_spec (hex T)).2
    have e2 := (Classical.choose_spec (hex T')).2
    have hS : (L.toGGP.luoOf.torusW (Classical.choose (hex T'))).map L.toGGP.luoOf.diagU =
        ((L.toGGP.luoOf.torusW (Classical.choose (hex T))).map L.toGGP.luoOf.diagU).map
          (MulAut.conj h').toMonoidHom := by
      exact (L.toGGP_luoOf_torusOf _).trans (e2.trans (he.trans
        (congrArg (fun S => S.map (MulAut.conj h').toMonoidHom)
          (e1.symm.trans (L.toGGP_luoOf_torusOf _).symm))))
    obtain ⟨g, hg, hgS⟩ := L.toGGP.luoOf.map_diagU_map_conj_eq hh' hS
    have hgS' : L.torusW (Classical.choose (hex T')) =
        (L.torusW (Classical.choose (hex T))).map (MulAut.conj g).toMonoidHom := by
      exact (L.toGGP_luoOf_torusW _).symm.trans (hgS.trans
        (congrArg (fun S => S.map (MulAut.conj g).toMonoidHom) (L.toGGP_luoOf_torusW _)))
    refine L.torusConj_iff.mpr ⟨g, hg, ?_⟩
    exact (congrArg (Subgroup.map L.diagU) hgS').trans (L.map_conj_map_diagU _ g)
  have : Finite (GSpinGGP.GammaClass L.toGGP) := _root_.GSpinGGP.finite_gammaClass L.toGGP
  refine Finite.of_surjective (α := GSpinGGP.GammaClass L.toGGP) (Quot.map φ hφ) fun c => ?_
  induction c using Quot.ind with | mk T => ?_
  obtain ⟨_, X, hX, rfl⟩ := T
  obtain ⟨x, hx, hxX⟩ :=
    L.toGGP.exists_isGammaElt_torusOf_eq_of_luo ((L.toGGP_luoOf_isGammaElt_iff X).2 hX)
  refine ⟨Quot.mk _ ⟨L.toGGP.torusOf x, x, hx, rfl⟩, Quot.sound ⟨1, L.HbarU.one_mem, ?_⟩⟩
  have e1 := (Classical.choose_spec (hex ⟨L.toGGP.torusOf x, x, hx, rfl⟩)).2
  have hid : ∀ S : Subgroup L.Ambˣ, S.map (MulAut.conj (1 : L.Ambˣ)).toMonoidHom = S := by
    intro S; ext; simp
  refine Eq.trans ?_ (hid _).symm
  exact ((L.toGGP_luoOf_torusOf X).symm.trans hxX).trans e1.symm

/-- **Waldspurger's index set is finite** (it embeds in Luo's, `exists_w1Class_embedding`). -/
theorem finite_w1Class : Finite L.W1Class := by
  have := L.finite_gammaClass
  obtain ⟨ι, hι, -⟩ := L.exists_w1Class_embedding
  exact Finite.of_injective ι hι

end Classes


/-! ## The discriminant identity

Waldspurger's integrand carries `D^H(Y) Δ(Y)^r` (2010 §7.9, p. 1219) and Luo's carries
`D^Ḡ(X)^{1/2} Δ(X)^{s − 1/2}` (Luo §7.1); at `X = (Y, Y ⊕ 0)` they are related by
`D^Ḡ(X) = D^{SO(W)}(Y)² Δ(Y)^{2r+1}` (`weylDiscLie_lie_diagLie`), computed here (it is not
printed in either source): `𝔤 = so(W) ⊕ so(V)`, and on `so(V) = so(W ⊕ (D ⊕ Z))`,
`ad (Y ⊕ 0)` has characteristic polynomial `charpoly (ad Y) · X^k · (charpoly Y)^{2r+1}`
(`charpoly_ad_prodMap_zero`). -/

section Disc

private theorem ad_mem {A : Type*} [Ring A] [Algebra F A] (𝔤 : LieSubalgebra F A) {X : A}
    (hX : X ∈ 𝔤) : ∀ Z ∈ 𝔤.toSubmodule,
      (LinearMap.mulLeft F X - LinearMap.mulRight F X) Z ∈ 𝔤.toSubmodule := fun Z hZ => by
  have := 𝔤.lie_mem hX hZ
  rwa [Ring.lie_def] at this

private theorem weylDiscLie_eq {A : Type*} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (𝔤 : LieSubalgebra F A) {X : A} (hX : X ∈ 𝔤) : weylDiscLie 𝔤 X =
      absF ((LinearMap.mulLeft F X - LinearMap.mulRight F X).restrict
        (ad_mem 𝔤 hX)).charpoly.trailingCoeff := by
  unfold weylDiscLie
  exact dite_eq_left_of_eq_true (eq_true (ad_mem 𝔤 hX))

private theorem trailingCoeff_pow' (p : Polynomial F) (n : ℕ) :
    (p ^ n).trailingCoeff = p.trailingCoeff ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← pow_zero (Polynomial.X : Polynomial F),
      Polynomial.trailingCoeff_X_pow]
  | succ n ih => rw [pow_succ, Polynomial.trailingCoeff_mul, ih, pow_succ]

/-- `|trailing coefficient of charpoly Y| = Δ(Y)` for semisimple `Y` (`W = ker Y ⊕ Y(W)`). -/
theorem absF_trailingCoeff_charpoly_eq_deltaW {Y : L.EndW} (hss : IsSS F Y) :
    absF (LinearMap.charpoly (L.asW Y)).trailingCoeff = L.deltaW Y := by
  have hc := isCompl_ker_range_of_isSemisimple (isSS_iff_isSemisimple.mp hss)
  obtain ⟨-, h⟩ := trailingCoeff_charpoly_of_isCompl hc rfl
    (fun v _ => LinearMap.mem_range_self (L.asW Y) v)
  have h' := congrArg absF h
  rw [absF_neg_one_pow_mul] at h'
  exact h'

/-- `Δ(Y) > 0` for semisimple `Y`. -/
theorem deltaW_pos {Y : L.EndW} (hss : IsSS F Y) : 0 < L.deltaW Y := by
  have hc := isCompl_ker_range_of_isSemisimple (isSS_iff_isSemisimple.mp hss)
  exact absF_pos (trailingCoeff_charpoly_of_isCompl hc rfl
    (fun v _ => LinearMap.mem_range_self (L.asW Y) v)).1

/-- `so(V)` of `L` is `so` of `QW ⊕ QZ`. -/
private def soVSkewEquiv :
    ↥L.soV.toSubmodule ≃ₗ[F] ↥(skewAdjointLieSubalgebra (bform (L.QW.prod L.QZ))) where
  toFun x := ⟨L.asV x.1, x.2⟩
  invFun x := ⟨L.ofV x.1, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `so(W)` of `L` is `so` of `QW`. -/
private def soWSkewEquiv : ↥L.soW.toSubmodule ≃ₗ[F] ↥(skewAdjointLieSubalgebra (bform L.QW)) where
  toFun x := ⟨L.asW x.1, x.2⟩
  invFun x := ⟨L.ofW x.1, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **`D^{SO(V)}(Y ⊕ 0) = D^{SO(W)}(Y) · |c|^{2r+1}`**, `c` the trailing coefficient of the
characteristic polynomial of `Y` (`charpoly_ad_prodMap_zero` for `V = W ⊕ (D ⊕ Z)`). -/
theorem weylDiscLie_soV_extLie {Y : L.EndW} (hY : Y ∈ L.soW) :
    weylDiscLie L.soV (L.extLie Y) = weylDiscLie L.soW Y *
      absF (LinearMap.charpoly (L.asW Y)).trailingCoeff ^ (2 * L.r + 1) := by
  have h1 := ad_mem L.soW hY
  have h2 := ad_mem L.soV (L.extLie_mem_soV hY)
  rw [weylDiscLie_eq L.soW hY, weylDiscLie_eq L.soV (L.extLie_mem_soV hY)]
  have key := charpoly_ad_prodMap_zero (Q₁ := L.QW) (Q₂ := L.QZ) L.isNondeg_QZ (Y := L.asW Y)
    ((L.soVSkewEquiv).conj ((LinearMap.mulLeft F (L.extLie Y) -
      LinearMap.mulRight F (L.extLie Y)).restrict h2)) (fun M => rfl)
    ((L.soWSkewEquiv).conj ((LinearMap.mulLeft F Y - LinearMap.mulRight F Y).restrict h1))
    (fun A => rfl)
  have kV := (LinearEquiv.charpoly_conj L.soVSkewEquiv _).symm.trans key
  have kW := LinearEquiv.charpoly_conj L.soWSkewEquiv
    ((LinearMap.mulLeft F Y - LinearMap.mulRight F Y).restrict h1)
  refine (congrArg (fun p : Polynomial F => absF p.trailingCoeff) kV).trans ?_
  rw [kW, Polynomial.trailingCoeff_mul, Polynomial.trailingCoeff_mul,
    Polynomial.trailingCoeff_X_pow, mul_one, trailingCoeff_pow', absF_mul, absF_pow,
    Module.finrank_fin_fun]

/-- `𝔤 = so(W) ⊕ so(V)`. -/
private def lieProdEquiv : ↥L.lie.toSubmodule ≃ₗ[F] ↥L.soW.toSubmodule × ↥L.soV.toSubmodule where
  toFun X := (⟨L.ofW (L.fstA X.1), X.2.1⟩, ⟨L.ofV (L.sndA X.1), X.2.2⟩)
  invFun p := ⟨L.pair (L.asW p.1.1) (L.asV p.2.1), p.1.2, p.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **`D^Ḡ(A, B) = D^{SO(W)}(A) D^{SO(V)}(B)`** (`𝔤 = so(W) ⊕ so(V)`, `ad` acting factorwise). -/
theorem weylDiscLie_lie_pair {A : L.EndW} (hA : A ∈ L.soW) {B : L.EndV} (hB : B ∈ L.soV) :
    weylDiscLie L.lie (L.pair (L.asW A) (L.asV B)) = weylDiscLie L.soW A * weylDiscLie L.soV B := by
  have hX : L.pair (L.asW A) (L.asV B) ∈ L.lie := ⟨hA, hB⟩
  have h0 := ad_mem L.lie hX
  have h1 := ad_mem L.soW hA
  have h2 := ad_mem L.soV hB
  rw [weylDiscLie_eq L.lie hX, weylDiscLie_eq L.soW hA, weylDiscLie_eq L.soV hB,
    ← LinearEquiv.charpoly_conj L.lieProdEquiv]
  have hconj : L.lieProdEquiv.conj ((LinearMap.mulLeft F (L.pair (L.asW A) (L.asV B)) -
      LinearMap.mulRight F (L.pair (L.asW A) (L.asV B))).restrict h0) =
      ((LinearMap.mulLeft F A - LinearMap.mulRight F A).restrict h1).prodMap
        ((LinearMap.mulLeft F B - LinearMap.mulRight F B).restrict h2) := by
    refine LinearMap.ext fun p => Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> rfl
  rw [hconj, LinearMap.charpoly_prodMap, Polynomial.trailingCoeff_mul, absF_mul]

/-- **`D^Ḡ(Y, Y ⊕ 0) = D^{SO(W)}(Y)² Δ(Y)^{2r+1}`** for semisimple `Y ∈ so(W)`
(`weylDiscLie_lie_pair`, `weylDiscLie_soV_extLie`, `absF_trailingCoeff_charpoly_eq_deltaW`). -/
theorem weylDiscLie_lie_diagLie {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y) :
    weylDiscLie L.lie (L.pair (L.asW Y) (L.extLie (L.asW Y))) =
      weylDiscLie L.soW Y ^ 2 * L.deltaW Y ^ (2 * L.r + 1) := by
  rw [show L.extLie (L.asW Y) = L.asV (L.extLie Y) from rfl,
    L.weylDiscLie_lie_pair hY (L.extLie_mem_soV hY), L.weylDiscLie_soV_extLie hY,
    L.absF_trailingCoeff_charpoly_eq_deltaW hss]
  ring

/-- `Δ(Y, Y ⊕ 0) = Δ(Y)`. -/
theorem delta_diagLie (Y : L.EndW) : L.delta (L.pair (L.asW Y) (L.extLie (L.asW Y))) = L.deltaW Y :=
  rfl

/-- **`D^Ḡ(X)^{1/2} Δ(X)^{s − 1/2} = D^{SO(W)}(Y) Δ(Y)^r Δ(Y)^s`** at `X = (Y, Y ⊕ 0)`, for
semisimple `Y ∈ so(W)` and every real `s`: the factor of Luo's integrand (Luo §7.1) against that
of Waldspurger's (2010 §7.9, p. 1219), times `Δ(Y)^s`. -/
theorem sqrt_weylDiscLie_mul_delta_rpow {Y : L.EndW} (hY : Y ∈ L.soW) (hss : IsSS F Y) (s : ℝ) :
    Real.sqrt (weylDiscLie L.lie (L.pair (L.asW Y) (L.extLie (L.asW Y)))) *
        L.delta (L.pair (L.asW Y) (L.extLie (L.asW Y))) ^ (s - 1 / 2) =
      weylDiscLie L.soW Y * L.deltaW Y ^ L.r * L.deltaW Y ^ s := by
  have hΔ := L.deltaW_pos hss
  have hD : 0 ≤ weylDiscLie L.soW Y := by
    unfold weylDiscLie; split_ifs
    · exact absF_nonneg _
    · exact le_rfl
  rw [L.weylDiscLie_lie_diagLie hY hss, L.delta_diagLie, Real.sqrt_eq_rpow,
    Real.mul_rpow (pow_nonneg hD 2) (pow_nonneg hΔ.le _), ← Real.rpow_natCast,
    ← Real.rpow_mul hD, ← Real.rpow_natCast (L.deltaW Y) (2 * L.r + 1), ← Real.rpow_mul hΔ.le,
    mul_assoc, ← Real.rpow_add hΔ]
  have e1 : ((2 : ℕ) : ℝ) * (1 / 2) = 1 := by norm_num
  have e2 : ((2 * L.r + 1 : ℕ) : ℝ) * (1 / 2) + (s - 1 / 2) = (L.r : ℝ) + s := by
    push_cast; ring
  rw [e1, Real.rpow_one, e2, Real.rpow_add hΔ, Real.rpow_natCast, mul_assoc]

end Disc

end LuoDatum

end GSpinGGP
