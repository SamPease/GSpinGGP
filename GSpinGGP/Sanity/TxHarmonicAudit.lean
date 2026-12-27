/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.TxHarmonic
import GSpinGGP.Literature.GSpin

/-!
# Sanity checks for the layer on `T_x` (`TraceFormula/TxHarmonic.lean`)

Non-vacuity of the proper parabolic subgroups of `T_x = torusOf x`:

* **none** (`not_isTxProperFlag_one`): for `x = 1`, `T_1` is the group of scalars (it acts trivially
  on `W`), which lies in every `P_Fl`; so `T_1` has no proper parabolic, and every function on
  `T_1(F)` is strongly cuspidal (`isTxStronglyCuspidal_one`), as for any group compact modulo its
  centre.
* **some** (`exists_isTxProperFlag_split4`): `W = F⁴` with `q(v) = v₀v₁ + v₂v₃` (split, Witt index
  `2`), `x` with `P(x) = −1` (so `W'_x = 0` and `x` is central in `GSpin(W)`, whence
  `T_x = GSpin(W)`, `torusOf_eq_top_split4`), and the isotropic line `F e₀`: it is `x`-stable and
  `T_x ⊄ P_Fl`, witnessed by the lift of the product of reflections `s_{e₂+e₃} s_{e₀+e₁}`, which
  maps `e₀` to `−e₁`.
-/

noncomputable section

open CliffordAlgebra

namespace GSpinGGP

namespace Sanity

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

open GGPData

/-! ## No proper parabolic for `x = 1` -/

/-- `T_1` acts trivially on `W`, so it stabilizes every flag. -/
theorem torusOf_one_le_flagStab (d : GGPData F) (Fl : IsotropicFlag d.QW) :
    d.torusOf 1 ≤ flagStab Fl := by
  intro t ht i
  have hid : (specP d.QW t : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) = LinearMap.id :=
    LinearMap.ext fun w => ht.2 w (by simp)
  rw [hid, Submodule.map_id]

theorem not_isTxProperFlag_one (d : GGPData F) (Fl : IsotropicFlag d.QW) :
    ¬ d.IsTxProperFlag 1 Fl :=
  fun h => h.2 (torusOf_one_le_flagStab d Fl)

/-- Every function on `T_1(F)` is strongly cuspidal (no proper parabolic). -/
theorem isTxStronglyCuspidal_one (d : GGPData F) (f : ↥(d.torusOf 1) → ℂ) :
    d.IsTxStronglyCuspidal 1 f :=
  fun Fl h => absurd h (not_isTxProperFlag_one d Fl)

/-! ## A split `W` of dimension `4` with a proper parabolic of `T_x` -/

/-- `q(v) = v₀v₁ + v₂v₃` on `F⁴`. -/
def split4Form : QuadraticForm F (Fin 4 → F) :=
  QuadraticMap.proj 0 1 + QuadraticMap.proj 2 3

omit [LocalField F] in
theorem split4Form_apply (v : Fin 4 → F) : split4Form (F := F) v = v 0 * v 1 + v 2 * v 3 := rfl

omit [LocalField F] in
theorem polar_split4Form (u v : Fin 4 → F) :
    QuadraticMap.polar (split4Form (F := F)) u v =
      u 0 * v 1 + u 1 * v 0 + u 2 * v 3 + u 3 * v 2 := by
  simp only [QuadraticMap.polar, split4Form_apply, Pi.add_apply]
  ring

theorem isNondeg_split4Form : IsNondeg (split4Form (F := F)) := by
  rw [isNondeg_iff]
  intro u hu
  have hp : ∀ v : Fin 4 → F, u 0 * v 1 + u 1 * v 0 + u 2 * v 3 + u 3 * v 2 = 0 := fun v => by
    have h2 := congrArg (fun B => B u v) (QuadraticMap.two_nsmul_associated F split4Form)
    simp only [LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply] at h2
    rw [hu v, smul_zero, polar_split4Form] at h2
    exact h2.symm
  have h0 := hp (Pi.single 1 1)
  have h1 := hp (Pi.single 0 1)
  have h2 := hp (Pi.single 3 1)
  have h3 := hp (Pi.single 2 1)
  simp at h0 h1 h2 h3
  funext i
  fin_cases i <;> simpa

/-- The GGP datum with `W = (F⁴, v₀v₁ + v₂v₃)`, `r = 0`, `ν = 1`. -/
abbrev split4Data : GGPData F where
  m := 4
  QW := split4Form
  nondeg := isNondeg_split4Form
  r := 0
  ν := 1

/-- An element `x₀ ∈ GSpin(W)` with `P(x₀) = −1` (`gspin_specP_surjective_SO`; `det(−1) = 1` in
dimension `4`). -/
theorem exists_specP_eq_neg :
    ∃ x : ↥(GSpin (split4Data (F := F)).QW),
      specP (split4Data (F := F)).QW x = LinearEquiv.neg F := by
  refine gspin_specP_surjective_SO _ (split4Data (F := F)).nondeg _ (fun v => ?_) ?_
  · exact QuadraticMap.map_neg _ v
  · have : ((LinearEquiv.neg F : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F)) : (Fin 4 → F) →ₗ[F] (Fin 4 → F)) =
        (-1 : F) • LinearMap.id := by ext; simp
    rw [this, LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun]
    norm_num

/-- `x₀` with `P(x₀) = −1`. -/
def negX : ↥(GSpin (split4Data (F := F)).QW) := (exists_specP_eq_neg (F := F)).choose

theorem specP_negX (v : Fin 4 → F) : specP (split4Data (F := F)).QW negX v = -v := by
  have := (exists_specP_eq_neg (F := F)).choose_spec
  change specP _ (exists_specP_eq_neg (F := F)).choose v = _
  rw [this]
  rfl

/-- `x₀` anticommutes with the vectors, hence commutes with the even part of `C(W)`. -/
theorem commute_negX_of_mem_evenOdd {y : CliffordAlgebra (split4Data (F := F)).QW}
    (hy : y ∈ evenOdd (split4Data (F := F)).QW 0) :
    Commute (((negX (F := F)) : (CliffordAlgebra (split4Data (F := F)).QW)ˣ) :
      CliffordAlgebra (split4Data (F := F)).QW) y := by
  let Q := (split4Data (F := F)).QW
  let a : CliffordAlgebra Q := (((negX : ↥(GSpin Q)) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  have hanti : ∀ v, a * ι Q v = -(ι Q v * a) := fun v => by
    rw [mul_ι_eq_ι_specP_mul, LinearEquiv.coe_coe, specP_negX, map_neg, neg_mul]
  change a * y = y * a
  induction y, hy using even_induction with
  | algebraMap r => exact (Algebra.commutes r a).symm
  | add y z _ _ hy hz => rw [mul_add, add_mul, hy, hz]
  | ι_mul_ι_mul m₁ m₂ y _ hy =>
    rw [← mul_assoc, ← mul_assoc, hanti, neg_mul, mul_assoc, hanti, mul_neg, neg_neg,
      mul_assoc, mul_assoc, hy, ← mul_assoc, ← mul_assoc]

/-- `x₀` is central in `GSpin(W)`, which lies in the even part of `C(W)`. -/
theorem commute_negX (t : ↥(GSpin (split4Data (F := F)).QW)) : Commute negX t :=
  Subtype.ext (Units.ext (commute_negX_of_mem_evenOdd (mem_evenOdd_zero_of_mem_GSpin t)))

theorem fixedSub_negX : fixedSub (negX (F := F)) = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  have h : specP (split4Data (F := F)).QW negX v - v = 0 := hv
  rw [specP_negX] at h
  have h2 : (2 : F) • v = 0 := by
    rw [two_smul, ← neg_eq_zero, neg_add, ← sub_eq_add_neg]; exact h
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **`T_{x₀} = GSpin(W)`**: `x₀` is central and `W'_{x₀} = 0`. -/
theorem torusOf_eq_top_split4 : (split4Data (F := F)).torusOf negX = ⊤ := by
  rw [eq_top_iff]
  intro t _
  refine ⟨Subgroup.mem_centralizer_singleton_iff.2 (commute_negX t).eq.symm, fun w hw => ?_⟩
  rw [fixedSub_negX, Submodule.mem_bot] at hw
  rw [hw, map_zero]

/-- `e₀`. -/
def e₀ : Fin 4 → F := Pi.single 0 1

omit [LocalField F] in
theorem split4Form_smul_e₀ (c : F) : split4Form (c • (e₀ : Fin 4 → F)) = 0 := by
  simp [split4Form_apply, e₀]

/-- The isotropic line `F e₀` as a flag `0 ⊊ F e₀`. -/
def lineFlag : IsotropicFlag (split4Data (F := F)).QW :=
  IsotropicFlag.ofFamily (fun _ : Fin 1 => (e₀ : Fin 4 → F))
    (linearIndependent_unique_iff.2 (by simp [e₀])) (by
      intro u hu
      rw [Set.range_const, Submodule.mem_span_singleton] at hu
      obtain ⟨c, rfl⟩ := hu
      exact split4Form_smul_e₀ c)

theorem mem_lineFlag_sub_one {v : Fin 4 → F} :
    v ∈ (lineFlag (F := F)).sub 1 ↔ ∃ c : F, c • e₀ = v := by
  have : (lineFlag (F := F)).sub 1 = Submodule.span F {e₀} := by
    change Submodule.span F (Set.range _) = _
    congr 1
    ext w
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨0, Nat.zero_lt_one⟩, h.symm⟩⟩
  rw [this, Submodule.mem_span_singleton]

/-- `s_{e₂+e₃} s_{e₀+e₁}`, lifted to `GSpin(W)`; it maps `e₀` to `−e₁`. -/
def moveE₀ : ↥(GSpin (split4Data (F := F)).QW) :=
  gspinPair _ (u := ![0, 0, 1, 1]) (w := ![1, 1, 0, 0])
    (by simp [split4Data, split4Form_apply]) (by simp [split4Data, split4Form_apply])

theorem specP_moveE₀_e₀ :
    specP (split4Data (F := F)).QW moveE₀ e₀ = -Pi.single 1 1 := by
  have h := congrArg (fun φ : (Fin 4 → F) →ₗ[F] (Fin 4 → F) => φ e₀)
    (specP_gspinPair (split4Data (F := F)).QW (u := ![0, 0, 1, 1]) (w := ![1, 1, 0, 0])
      (by simp [split4Data, split4Form_apply]) (by simp [split4Data, split4Form_apply]))
  simp only [LinearEquiv.coe_coe] at h
  rw [moveE₀, h]
  funext i
  fin_cases i <;>
    simp [quadReflection_apply, split4Data, polar_split4Form, split4Form_apply, e₀,
      Matrix.vecHead, Matrix.vecTail]

/-- **A proper parabolic subgroup of `T_x`**: the line `F e₀` is `x₀`-stable and
`T_{x₀} = GSpin(W) ⊄ P_{F e₀}`. -/
theorem isTxProperFlag_lineFlag : (split4Data (F := F)).IsTxProperFlag negX lineFlag := by
  refine ⟨?_, fun hle => ?_⟩
  · rw [IsXStableFlag, mem_flagStab_iff]
    intro i v hv
    rw [specP_negX]
    exact neg_mem hv
  · have hm : moveE₀ ∈ flagStab (lineFlag (F := F)) := by
      apply hle
      rw [torusOf_eq_top_split4]
      exact Subgroup.mem_top _
    have h1 := (mem_flagStab_iff.1 hm) 1 e₀ (mem_lineFlag_sub_one.2 ⟨1, one_smul _ _⟩)
    rw [specP_moveE₀_e₀, mem_lineFlag_sub_one] at h1
    obtain ⟨c, hc⟩ := h1
    have := congrFun hc 1
    simp [e₀] at this

theorem exists_isTxProperFlag_split4 :
    ∃ (x : ↥(GSpin (split4Data (F := F)).QW)) (Fl : IsotropicFlag (split4Data (F := F)).QW),
      (split4Data (F := F)).IsTxProperFlag x Fl :=
  ⟨negX, lineFlag, isTxProperFlag_lineFlag⟩

end Sanity

end GSpinGGP
