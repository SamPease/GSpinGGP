/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LeviLie
import GSpinGGP.GGP.WtSpan
import GSpinGGP.Foundations.GSpinExp

/-!
# The exponential on a Levi subgroup

For a splitting `(b, wt)` of an isotropic flag, the exponential of a small element of the Levi
Lie algebra `flagLeviLie Q b wt` lies in the Levi subgroup `flagLevi b wt`: `e^X ∈ GSpin(V)`
(`MovedPart.exists_nhds_expA_mem_GSpin`), and conjugation by `e^X` is `e^{ad X}` on `C(V)`, which
preserves `ι(V_w)` for every weight space `V_w` because `ad X` does (`exists_nhds_expA_conj_mem`).

* `exists_nhds_expA_mem_flagLevi`: `e^X ∈ flagLevi b wt` for small `X ∈ flagLeviLie Q b wt`;
* `GGPData.FlagLeviDatum.eventually_expA_mem_Mamb`: `e^X ∈ M(F) = L.Mamb` for small `X ∈ 𝔩 = L.lie`;
* `GGPData.FlagLeviDatum.eventually_mul_expA_mem_Mamb`: `x e^X ∈ M(F)` for `x ∈ M(F)` and small
  `X ∈ 𝔩`.

The last statement is what makes a local expansion `θ(x e^X) = ∑_O c_O ĵ(O, X)` of a function on
`M(F)` at a semisimple `x ∈ M(F)` (`HasGermExpansion L.Mamb L.lie …`) a condition on `θ` near `x`.
-/

noncomputable section

open Filter Topology Module CliffordAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

section Flag

variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V] {Q : QuadraticForm F V}
  {κ : Type*}

omit [Module.Finite F V] in
/-- An element of the Levi Lie algebra maps each weight space into itself. -/
theorem adV_mem_wtSpan_of_mem_flagLeviLie {b : Basis κ F V} {wt : κ → ℤ}
    {X : CliffordAlgebra Q} (hX : X ∈ flagLeviLie Q b wt) {w : ℤ} {v : V}
    (hv : v ∈ wtSpan b wt w) : adV Q X v ∈ wtSpan b wt w := by
  rw [← isHomog_iff_mem_wtSpan, isHomog_iff_wtProj] at hv ⊢
  have h := congr($(hX.2 w) v)
  simp only [LinearMap.comp_apply] at h
  rw [← h, hv]

variable (Q) in
/-- **`e^X` lies in the Levi subgroup for small `X` in its Lie algebra**: for `X ∈ flagLeviLie Q b
wt` near `0`, `e^X ∈ GSpin(V)` (`MovedPart.exists_nhds_expA_mem_GSpin`), and `P(e^X) v =
e^X v e^{-X}` lies in `V_w` for `v ∈ V_w`, since conjugation by `e^X` preserves the `ad X`-stable
subspace `ι(V_w)` (`exists_nhds_expA_conj_mem`). -/
theorem exists_nhds_expA_mem_flagLevi (b : Basis κ F V) (wt : κ → ℤ) :
    ∃ U ∈ 𝓝 (0 : CliffordAlgebra Q), ∀ X ∈ U, X ∈ flagLeviLie Q b wt →
      ∃ g ∈ flagLevi (Q := Q) b wt,
        ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = expA F X := by
  obtain ⟨U₁, hU₁, hG⟩ := MovedPart.exists_nhds_expA_mem_GSpin (F := F) Q
  obtain ⟨U₂, hU₂, hconj⟩ := exists_nhds_expA_conj_mem (F := F) (A := CliffordAlgebra Q)
  obtain ⟨U₃, hU₃, hinv⟩ := expA_mul_expA_neg F (A := CliffordAlgebra Q)
  refine ⟨U₁ ∩ U₂ ∩ U₃, inter_mem (inter_mem hU₁ hU₂) hU₃, ?_⟩
  rintro X ⟨⟨h1, h2⟩, h3⟩ hX
  obtain ⟨g, hg⟩ := hG X h1 hX.1
  have hginv : (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
      expA F (-X) := Units.inv_eq_of_mul_eq_one_right (by rw [hg]; exact hinv X h3)
  refine ⟨g, mem_flagLevi_iff.2 fun j => ?_, hg⟩
  set R : Submodule F (CliffordAlgebra Q) := (wtSpan b wt (wt j)).map (ι Q)
  have hR : ∀ r ∈ R, X * r - r * X ∈ R := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨adV Q X v, adV_mem_wtSpan_of_mem_flagLeviLie hX hv, ι_adV hX.1 v⟩
  have hmem := hconj X h2 R hR (ι Q (b j)) ⟨b j, basis_mem_wtSpan j, rfl⟩
  rw [← hg, ← hginv, ← ι_specP] at hmem
  obtain ⟨v, hv, hv'⟩ := hmem
  rw [isHomog_iff_mem_wtSpan, ← ι_injective Q hv']
  exact hv

end Flag

namespace GGPData.FlagLeviDatum

variable {d : GGPData F} (L : d.FlagLeviDatum)

/-- **`e^X ∈ M(F)` for `X ∈ 𝔩` near `0`** (componentwise `exists_nhds_expA_mem_flagLevi`). -/
theorem eventually_expA_mem_Mamb :
    ∀ᶠ X in 𝓝 (0 : d.ambient), X ∈ L.lie →
      ∃ m : ↥L.Mamb, ((m : d.ambientˣ) : d.ambient) = expA F X := by
  obtain ⟨U₁, hU₁, h₁⟩ := exists_nhds_expA_mem_flagLevi (F := F) d.QW L.bW L.wtW
  obtain ⟨U₂, hU₂, h₂⟩ := exists_nhds_expA_mem_flagLevi (F := F) d.QV L.bV L.wtV
  have hf : (fun X : d.ambient => X.1) ⁻¹' U₁ ∈ 𝓝 (0 : d.ambient) :=
    _root_.continuous_fst.continuousAt.preimage_mem_nhds hU₁
  have hs : (fun X : d.ambient => X.2) ⁻¹' U₂ ∈ 𝓝 (0 : d.ambient) :=
    _root_.continuous_snd.continuousAt.preimage_mem_nhds hU₂
  filter_upwards [hf, hs, eventually_expA_ambient d] with X hX1 hX2 hX hXl
  obtain ⟨g₁, hg₁M, hg₁⟩ := h₁ X.1 hX1 hXl.1
  obtain ⟨g₂, hg₂M, hg₂⟩ := h₂ X.2 hX2 hXl.2
  refine ⟨⟨_, d.pair (g₁, g₂), ⟨hg₁M, hg₂M⟩, rfl⟩, Prod.ext ?_ ?_⟩
  · rw [hX.1]; exact hg₁
  · rw [hX.2]; exact hg₂

/-- **`x e^X ∈ M(F)` for `x ∈ M(F)` and `X ∈ 𝔩` near `0`.** -/
theorem eventually_mul_expA_mem_Mamb (x : ↥L.Mamb) :
    ∀ᶠ X in 𝓝 (0 : d.ambient), X ∈ L.lie →
      ∃ y : ↥L.Mamb,
        ((y : d.ambientˣ) : d.ambient) = ((x : d.ambientˣ) : d.ambient) * expA F X := by
  filter_upwards [L.eventually_expA_mem_Mamb] with X hX hXl
  obtain ⟨m, hm⟩ := hX hXl
  exact ⟨x * m, by rw [← hm]; rfl⟩

end GGPData.FlagLeviDatum

end GSpinGGP
