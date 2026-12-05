/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LieTorusFinrank
import GSpinGGP.TraceFormula.OrbitSpecUnique
import GSpinGGP.GGP.SemisimpleNbhd

/-!
# `rank 𝔤⁰_{(X,X)} = rank 𝔤⁰` on `𝔱⁰_♮`, and the scaling of the Lie torus integrals

For `T = T_x` (`x ∈ Γ(G,H)`) and `X ∈ 𝔱⁰_♮`, with `W' = ker X` and `V' = W' ⊕ Z = ker X` on `V`:

* `mem_killPart_fst_iff`, `mem_killPart_snd_iff`: the skew endomorphisms of `W` (resp. `V`)
  commuting with `ad X` and killing `W'` (resp. `V'`) are the `ad Y`, `Y ∈ 𝔱⁰`; so both *kill
  parts* have dimension `dim 𝔱⁰` and are abelian.
* `lieRank_lieCentralizer_lieZero_eq`: `rank 𝔤⁰_a` is the sum of the minima of the factors.
* `lieRank_lieCentralizer_diagLie`: hence (`le_finrank_lieCentralizer_soSub`,
  `exists_finrank_lieCentralizer_soSub_le`)
  `rank 𝔤⁰_{(X,X)} = ⌊dim W'/2⌋ + ⌊dim V'/2⌋ + 2 dim 𝔱⁰ = ⌊dim W/2⌋ + ⌊dim V/2⌋ = rank 𝔤⁰`,
  using `dim W − dim W' = 2 dim 𝔱⁰` (`sub_finrank_commonFixed_eq_two_mul'`).
* `torusIntegralLie_lieScale_sq_eq`: the scaling identity
  `∫_{𝔱⁰} D^{1/2} c_{M_{t²}θ,O_X} Δ^{s−1/2} = |t²|^{2s dim 𝔱⁰} ∫_{𝔱⁰} D^{1/2} c_{θ,O_X} Δ^{s−1/2}`,
  without hypotheses on ranks or dimensions.
-/

noncomputable section

open Module LinearMap

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- **`dim W − dim W^T = 2 dim 𝔱⁰`** for a torus `T` of `𝒯` (`dim W''_x` is even,
`even_finrank_movedSub`). -/
theorem sub_finrank_commonFixed_eq_two_mul' (T : d.GammaTorus) :
    d.m - finrank F ↥(commonFixed T.1) = 2 * finrank F ↥(d.lieTorus T.1) :=
  d.sub_finrank_commonFixed_eq_two_mul T fun x hx => even_finrank_movedSub d.nondeg x hx.1

/-! ## `rank 𝔤⁰_a` from the factors -/

/-- **`rank 𝔤⁰_a = r₁ + r₂`** when `r₁` (resp. `r₂`) is the minimum of `dim so_Cliff(W)_{a₁,Z}`
over `Z ∈ so_Cliff(W)_{a₁}` (resp. of `dim so_Cliff(V)_{a₂,Z}`), since
`𝔤⁰_{a,Y} = so_Cliff(W)_{a₁,Y₁} × so_Cliff(V)_{a₂,Y₂}`. -/
theorem lieRank_lieCentralizer_lieZero_eq {a₁ : CliffordAlgebra d.QW} {a₂ : CliffordAlgebra d.QV}
    {r₁ r₂ : ℕ}
    (h₁ : ∀ Z ∈ lieCentralizer (soSub d.QW) a₁,
      r₁ ≤ finrank F ↥(lieCentralizer (lieCentralizer (soSub d.QW) a₁) Z))
    (h₁' : ∃ Z ∈ lieCentralizer (soSub d.QW) a₁,
      finrank F ↥(lieCentralizer (lieCentralizer (soSub d.QW) a₁) Z) ≤ r₁)
    (h₂ : ∀ Z ∈ lieCentralizer (soSub d.QV) a₂,
      r₂ ≤ finrank F ↥(lieCentralizer (lieCentralizer (soSub d.QV) a₂) Z))
    (h₂' : ∃ Z ∈ lieCentralizer (soSub d.QV) a₂,
      finrank F ↥(lieCentralizer (lieCentralizer (soSub d.QV) a₂) Z) ≤ r₂) :
    lieRank (lieCentralizer d.lieZero (a₁, a₂)) = r₁ + r₂ := by
  set a : d.ambient := (a₁, a₂)
  obtain ⟨Z₁, hZ₁, e₁⟩ := h₁'
  obtain ⟨Z₂, hZ₂, e₂⟩ := h₂'
  have hmem : ((Z₁, Z₂) : d.ambient) ∈ lieCentralizer d.lieZero a :=
    d.mem_lieCentralizer_lieZero_iff.2 ⟨hZ₁, hZ₂⟩
  have : Nonempty ↥(lieCentralizer d.lieZero a) := ⟨⟨_, hmem⟩⟩
  refine le_antisymm ?_ (le_ciInf fun Y => ?_)
  · refine (ciInf_le (OrderBot.bddBelow _) (⟨_, hmem⟩ : lieCentralizer d.lieZero a)).trans ?_
    rw [d.finrank_lieCentralizer_lieCentralizer_lieZero]
    exact Nat.add_le_add e₁ e₂
  · have hY := d.mem_lieCentralizer_lieZero_iff.1 Y.2
    rw [d.finrank_lieCentralizer_lieCentralizer_lieZero]
    exact Nat.add_le_add (h₁ _ hY.1) (h₂ _ hY.2)

/-! ## The kill parts at `X ∈ 𝔱⁰_♮` -/

/-- **The kill part on `W` is `ad 𝔱⁰`**: a skew `M` commuting with `ad X` and killing `W' = ker X`
is `ad Y` with `Y ∈ 𝔱⁰` (`IsGammaEltLie`), and conversely. -/
theorem mem_killPart_fst_iff {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) {X : CliffordAlgebra d.QW}
    (hX : d.IsGammaEltLie (d.torusOf x) X) {M : Module.End F (Fin d.m → F)} :
    M ∈ soCent d.QW (adV d.QW X) ⊓ killSub (ker (adV d.QW X)) ↔
      ∃ Y ∈ d.lieTorus (d.torusOf x), adV d.QW Y = M := by
  constructor
  · rintro ⟨hMc, hMA⟩
    obtain ⟨Y, hY, rfl⟩ := exists_mem_soSub_adV_eq d.nondeg M (mem_soCent.1 hMc).1
    have hYX : Y * X = X * Y :=
      commute_of_adV_commute d.nondeg hY.1 hX.1.1.1 (mem_soCent.1 hMc).2
    exact ⟨Y, hX.2.2 Y hY hYX fun w hw => hMA w (by rw [hX.2.1]; exact hw), rfl⟩
  · rintro ⟨Y, hY, rfl⟩
    refine ⟨mem_soCent.2 ⟨bform_adV hY.1.1, (d.commute_adV_of_mem_lieTorus hx hY hX.1).eq⟩,
      fun a ha => hY.2.2 a ?_⟩
    rw [← hX.2.1]; exact ha

/-- **The kill part on `V` is `ad 𝔱⁰ ⊕ 0`**: a skew `M` on `V` commuting with `ad X` and killing
`V' = W' ⊕ Z` is `(w, z) ↦ (ad Y w, 0)` with `Y ∈ 𝔱⁰` (its `W`-part lies in the kill part on `W`,
`mem_killPart_fst_iff`), and conversely. -/
theorem mem_killPart_snd_iff {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) {X : CliffordAlgebra d.QW}
    (hX : d.IsGammaEltLie (d.torusOf x) X) {M : Module.End F d.V} :
    M ∈ soCent d.QV (adV d.QV (d.diagLie X).2) ⊓ killSub (ker (adV d.QV (d.diagLie X).2)) ↔
      ∃ Y ∈ d.lieTorus (d.torusOf x), adV d.QV (d.diagLie Y).2 = M := by
  have hX0 : X ∈ soSub d.QW := hX.1.1
  constructor
  · rintro ⟨hMc, hMA⟩
    obtain ⟨hMs, hME⟩ := mem_soCent.1 hMc
    have hMz : ∀ z : d.Z, M (0, z) = 0 := fun z => hMA _ (by
      rw [d.ker_adV_diagLie_snd hX0]; exact ⟨zero_mem _, trivial⟩)
    obtain ⟨Y, hY, hYM⟩ := (d.mem_killPart_fst_iff hx hX (M := d.wPart M)).1
      ⟨mem_soCent.2 ⟨d.wPart_skew hMs hMz, d.wPart_commute (d.adV_diagLie_snd hX0) hME⟩,
        fun a ha => by
          change (M (a, 0)).1 = 0
          rw [hMA (a, 0) (by rw [d.ker_adV_diagLie_snd hX0]; exact ⟨ha, trivial⟩), Prod.fst_zero]⟩
    refine ⟨Y, hY, LinearMap.ext fun v => ?_⟩
    change adV d.QV (d.diagLie Y).2 (v.1, v.2) = M v
    rw [d.adV_diagLie_snd hY.1 v.1 v.2, d.apply_eq_of_skew hMs hMz v, hYM]
    rfl
  · rintro ⟨Y, hY, rfl⟩
    have hY0 : Y ∈ soSub d.QW := hY.1
    refine ⟨mem_soCent.2 ⟨bform_adV (d.diagLie_mem_lieZero hY0).2.1, ?_⟩, fun v hv => ?_⟩
    · refine LinearMap.ext fun ⟨w, z⟩ => ?_
      change adV d.QV (d.diagLie Y).2 (adV d.QV (d.diagLie X).2 (w, z)) =
        adV d.QV (d.diagLie X).2 (adV d.QV (d.diagLie Y).2 (w, z))
      rw [d.adV_diagLie_snd hX0, d.adV_diagLie_snd hY0, d.adV_diagLie_snd hX0,
        d.adV_diagLie_snd hY0]
      have := LinearMap.congr_fun (d.commute_adV_of_mem_lieTorus hx hY hX.1).eq w
      simp only [mul_apply_eq_comp] at this
      rw [this]
    · rw [d.ker_adV_diagLie_snd hX0] at hv
      change adV d.QV (d.diagLie Y).2 (v.1, v.2) = 0
      rw [d.adV_diagLie_snd hY0, hY.2.2 v.1 (by rw [← hX.2.1]; exact hv.1)]
      rfl

/-- `dim (kill part on W) = dim 𝔱⁰`. -/
theorem finrank_killPart_fst {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) {X : CliffordAlgebra d.QW}
    (hX : d.IsGammaEltLie (d.torusOf x) X) :
    finrank F ↥(soCent d.QW (adV d.QW X) ⊓ killSub (ker (adV d.QW X))) =
      finrank F ↥(d.lieTorus (d.torusOf x)) := by
  have heq : soCent d.QW (adV d.QW X) ⊓ killSub (ker (adV d.QW X)) =
      range ((adV d.QW).domRestrict (d.lieTorus (d.torusOf x))) := by
    ext M
    rw [d.mem_killPart_fst_iff hx hX, LinearMap.range_domRestrict, Submodule.mem_map]
  rw [heq, LinearMap.finrank_range_of_inj]
  intro Y Y' h
  have h0 : adV d.QW ((Y : CliffordAlgebra d.QW) - Y') = 0 := by
    rw [map_sub, sub_eq_zero]; exact h
  exact Subtype.ext (sub_eq_zero.1
    (eq_zero_of_mem_soSub_of_adV_eq_zero d.nondeg (sub_mem Y.2.1 Y'.2.1) h0))

/-- `dim (kill part on V) = dim 𝔱⁰`. -/
theorem finrank_killPart_snd {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) {X : CliffordAlgebra d.QW}
    (hX : d.IsGammaEltLie (d.torusOf x) X) :
    finrank F ↥(soCent d.QV (adV d.QV (d.diagLie X).2) ⊓
        killSub (ker (adV d.QV (d.diagLie X).2))) =
      finrank F ↥(d.lieTorus (d.torusOf x)) := by
  have heq : soCent d.QV (adV d.QV (d.diagLie X).2) ⊓ killSub (ker (adV d.QV (d.diagLie X).2)) =
      range ((adV d.QV ∘ₗ
        (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)).toLinearMap).domRestrict
          (d.lieTorus (d.torusOf x))) := by
    ext M
    rw [d.mem_killPart_snd_iff hx hX, LinearMap.range_domRestrict, Submodule.mem_map]
    rfl
  rw [heq, LinearMap.finrank_range_of_inj]
  intro Y Y' h
  have hY : ((Y : CliffordAlgebra d.QW) - Y') ∈ soSub d.QW := sub_mem Y.2.1 Y'.2.1
  have h0 : adV d.QW ((Y : CliffordAlgebra d.QW) - Y') = 0 := by
    refine LinearMap.ext fun w => ?_
    have e : (adV d.QV ∘ₗ (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)).toLinearMap)
        ((Y : CliffordAlgebra d.QW) - Y') = 0 := by
      rw [map_sub, sub_eq_zero]; exact h
    have := LinearMap.congr_fun e (w, 0)
    change adV d.QV (d.diagLie _).2 (w, 0) = 0 at this
    rw [d.adV_diagLie_snd hY] at this
    exact congrArg Prod.fst this
  exact Subtype.ext (sub_eq_zero.1 (eq_zero_of_mem_soSub_of_adV_eq_zero d.nondeg hY h0))

/-! ## The rank of `𝔤⁰_{(X,X)}` -/

/-- The kill part on `W` is abelian. -/
theorem killPart_fst_comm {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) {X : CliffordAlgebra d.QW}
    (hX : d.IsGammaEltLie (d.torusOf x) X) :
    ∀ M ∈ soCent d.QW (adV d.QW X) ⊓ killSub (ker (adV d.QW X)),
      ∀ M' ∈ soCent d.QW (adV d.QW X) ⊓ killSub (ker (adV d.QW X)), M * M' = M' * M := by
  intro M hM M' hM'
  obtain ⟨Y, hY, rfl⟩ := (d.mem_killPart_fst_iff hx hX).1 hM
  obtain ⟨Y', hY', rfl⟩ := (d.mem_killPart_fst_iff hx hX).1 hM'
  exact (d.commute_adV_of_mem_lieTorus hx hY hY').eq

/-- The kill part on `V` is abelian. -/
theorem killPart_snd_comm {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) {X : CliffordAlgebra d.QW}
    (hX : d.IsGammaEltLie (d.torusOf x) X) :
    ∀ M ∈ soCent d.QV (adV d.QV (d.diagLie X).2) ⊓ killSub (ker (adV d.QV (d.diagLie X).2)),
      ∀ M' ∈ soCent d.QV (adV d.QV (d.diagLie X).2) ⊓ killSub (ker (adV d.QV (d.diagLie X).2)),
        M * M' = M' * M := by
  intro M hM M' hM'
  obtain ⟨Y, hY, rfl⟩ := (d.mem_killPart_snd_iff hx hX).1 hM
  obtain ⟨Y', hY', rfl⟩ := (d.mem_killPart_snd_iff hx hX).1 hM'
  refine LinearMap.ext fun ⟨w, z⟩ => ?_
  change adV d.QV (d.diagLie Y).2 (adV d.QV (d.diagLie Y').2 (w, z)) =
    adV d.QV (d.diagLie Y').2 (adV d.QV (d.diagLie Y).2 (w, z))
  rw [d.adV_diagLie_snd hY.1, d.adV_diagLie_snd hY'.1, d.adV_diagLie_snd hY.1,
    d.adV_diagLie_snd hY'.1]
  have := LinearMap.congr_fun (d.commute_adV_of_mem_lieTorus hx hY hY').eq w
  simp only [mul_apply_eq_comp] at this
  rw [this]

/-- **`rank 𝔤⁰ = ⌊dim W/2⌋ + ⌊dim V/2⌋`**. -/
theorem lieRank_lieZero :
    lieRank d.lieZero = finrank F (Fin d.m → F) / 2 + finrank F d.V / 2 := by
  have e := d.lieRank_lieCentralizer_lieZero_eq (a₁ := 0) (a₂ := 0)
    (fun _ hZ => le_finrank_lieCentralizer_soSub_zero d.nondeg hZ)
    (exists_finrank_lieCentralizer_soSub_zero_le d.nondeg)
    (fun _ hZ => le_finrank_lieCentralizer_soSub_zero d.nondeg_QV hZ)
    (exists_finrank_lieCentralizer_soSub_zero_le d.nondeg_QV)
  rwa [Prod.mk_zero_zero, lieCentralizer_zero] at e

/-- **`rank 𝔤⁰_{(X,X)} = ⌊dim W'/2⌋ + dim 𝔱⁰ + ⌊dim V'/2⌋ + dim 𝔱⁰`** for `X ∈ 𝔱⁰_♮`,
`W' = ker X`, `V' = W' ⊕ Z` (the kill parts are `ad 𝔱⁰`, abelian). -/
theorem lieRank_lieCentralizer_diagLie_eq {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    {X : CliffordAlgebra d.QW} (hX : d.IsGammaEltLie (d.torusOf x) X) :
    lieRank (lieCentralizer d.lieZero (d.diagLie X)) =
      (finrank F ↥(ker (adV d.QW X)) / 2 + finrank F ↥(d.lieTorus (d.torusOf x))) +
      (finrank F ↥(ker (adV d.QV (d.diagLie X).2)) / 2 +
        finrank F ↥(d.lieTorus (d.torusOf x))) := by
  have hX0 : X ∈ soSub d.QW := hX.1.1
  have hXV : (d.diagLie X).2 ∈ soSub d.QV := (d.diagLie_mem_lieZero hX0).2
  have hcW := d.isCompl_ker_adV hx hX
  have hcV := d.isCompl_ker_adV_snd hx hX
  change lieRank (lieCentralizer d.lieZero (X, (d.diagLie X).2)) = _
  rw [d.lieRank_lieCentralizer_lieZero_eq
    (fun _ hZ => le_finrank_lieCentralizer_soSub d.nondeg hX0 hcW (d.killPart_fst_comm hx hX) hZ)
    (exists_finrank_lieCentralizer_soSub_le d.nondeg hX0 hcW)
    (fun _ hZ => le_finrank_lieCentralizer_soSub d.nondeg_QV hXV hcV
      (d.killPart_snd_comm hx hX) hZ)
    (exists_finrank_lieCentralizer_soSub_le d.nondeg_QV hXV hcV),
    d.finrank_killPart_fst hx hX, d.finrank_killPart_snd hx hX]

/-- **`rank 𝔤⁰_{(X,X)} = rank 𝔤⁰`** for `X ∈ 𝔱⁰_♮` (Thesis §12.1, proof of (12.1.15);
BP Astérisque 418, §11.2): both are `⌊dim W/2⌋ + ⌊dim V/2⌋`
(`lieRank_lieCentralizer_diagLie_eq`, `lieRank_lieZero`), since `dim W − dim ker X = 2 dim 𝔱⁰`
and `ker X|_V = ker X ⊕ Z`. -/
theorem lieRank_lieCentralizer_diagLie (T : d.GammaTorus) {X : CliffordAlgebra d.QW}
    (hX : d.IsGammaEltLie T.1 X) :
    lieRank (lieCentralizer d.lieZero (d.diagLie X)) = lieRank d.lieZero := by
  have hdim := d.sub_finrank_commonFixed_eq_two_mul' T
  obtain ⟨_, x, hx, rfl⟩ := T
  have hX' : d.IsGammaEltLie (d.torusOf x) X := hX
  have hdim' : d.m - finrank F ↥(commonFixed (d.torusOf x)) =
      2 * finrank F ↥(d.lieTorus (d.torusOf x)) := hdim
  rw [d.lieRank_lieCentralizer_diagLie_eq hx hX', d.lieRank_lieZero,
    d.ker_adV_diagLie_snd hX'.1.1, d.finrank_prod_top, hX'.2.1]
  have hdV : finrank F d.V = d.m + (2 * d.r + 1) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  have hle : finrank F ↥(commonFixed (d.torusOf x)) ≤ d.m :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun F)
  rw [hdV, Module.finrank_fin_fun]
  omega

/-! ## The scaling identity -/

/-- **Homogeneity of the Lie torus integrals with the exponent `2s dim 𝔱⁰`** (Thesis §12.1,
proof of (12.1.15); BP Astérisque 418, §11.2, proof of (11.2.19)): for `θ` a quasi-character on
`𝔤⁰`, `t ∈ F^×` and `T` a torus of `Γ^Lie(G,H)`,
`∫_{𝔱⁰} D^{1/2} c_{M_{t²}θ,O_X} Δ^{s−1/2} = |t²|^{2s dim 𝔱⁰} ∫_{𝔱⁰} D^{1/2} c_{θ,O_X} Δ^{s−1/2}`
(`torusIntegralLie_lieScale_sq_of_rank` with `lieRank_lieCentralizer_diagLie` and
`sub_finrank_commonFixed_eq_two_mul'`). -/
theorem torusIntegralLie_lieScale_sq_eq (ψ : NontrivialAddChar F) (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) (T : d.GammaTorus) {t : F} (ht : t ≠ 0) {θ : ↥d.lieZero → ℂ}
    (hθ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ) (s : ℝ) :
    d.torusIntegralLie ψ (GSpinGGP.lieScale (t ^ 2) θ) T.1 s =
      ((absF (t ^ 2) ^ (2 * s * (finrank F ↥(d.lieTorus T.1) : ℝ)) : ℝ) : ℂ) *
        d.torusIntegralLie ψ θ T.1 s :=
  d.torusIntegralLie_lieScale_sq_of_rank ψ hW hV T ht hθ s
    (fun _ hX => d.lieRank_lieCentralizer_diagLie T hX) (d.sub_finrank_commonFixed_eq_two_mul' T)

end GGPData

end GSpinGGP
