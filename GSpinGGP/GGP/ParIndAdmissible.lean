/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.Levi
import GSpinGGP.Foundations.IrreducibleSubrep
import TauCeti.RepresentationTheory.Smooth.Averaging

/-!
# Admissibility of the parabolically induced representation `i_P^G(σ)`

`GGPData.isAdmissible_parInd`: if `σ` is an admissible unitary representation of the Levi
quotient `M = P/U`, then the unitary induction `i_P^G(σ)` (`GGPData.parInd`) is admissible
(W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
groups*, 1995 notes, Thm. 2.4.1(d), p. 26 (proof p. 27), and §3.1, p. 32).

For a compact open `K₀ ⊆ G(F)`:
* `ParIndData.finiteDimensional_preFix`: the `K₀`-fixed induced functions form a
  finite-dimensional space. Such an `f` is determined by its values at representatives of the finite
  set `K / (K ∩ K₀)` (`G = P K`), and `f(g)` is fixed by the image in `M` of `P ∩ g K₀ g⁻¹`, a
  compact open subgroup of `M` (`ParIndData.toFun_mem_fixedSpace`; `δ_P` is trivial on it).
* `ParIndData.fixedSpace_parInd_le`: every `K₀`-fixed vector of the completion lies in the closure
  of the image of those functions (averaging smooth induced functions over `K₀` with
  `Representation.smoothAverage`, then using density of `smoothSpace`).
-/

open MeasureTheory Topology

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

namespace GGPData.ParIndData

variable (D : d.ParIndData)

/-- The `K₀`-fixed continuous induced functions (automatically in `D.smoothSpace` when `K₀` is
open). -/
def preFix (K₀ : Subgroup ↥d.G) : Submodule ℂ D.Pre where
  carrier := {f | ∀ k ∈ K₀, D.rightTransLin k f = f}
  zero_mem' := fun k _ => map_zero _
  add_mem' := fun hf hg k hk => by rw [map_add, hf k hk, hg k hk]
  smul_mem' := fun c _ hf k hk => by rw [map_smul, hf k hk]

theorem toFun_mul_of_mem_preFix {K₀ : Subgroup ↥d.G} {f : D.Pre} (hf : f ∈ D.preFix K₀)
    (g : ↥d.G) {k : ↥d.G} (hk : k ∈ K₀) : D.toFun f (g * k) = D.toFun f g := by
  have := congrArg (fun f' => D.toFun f' g) (hf k hk)
  simpa only [toFun_rightTransLin] using this

/-- An induced function that is right `K'`-invariant lies in `D.preFix K'`. -/
theorem mem_preFix_of_toFun {K' : Subgroup ↥d.G} (f : D.Pre)
    (h : ∀ x, ∀ k ∈ K', D.toFun f (x * k) = D.toFun f x) : f ∈ D.preFix K' := fun k hk => by
  have e : D.toFun (D.rightTransLin k f) = D.toFun f := funext fun x => h x k hk
  exact Subtype.val_injective e

/-- A `K'`-fixed induced function is smooth if `K'` is open. -/
theorem toFun_mem_smoothSpace (f : D.Pre) {K' : Subgroup ↥d.G}
    (ho : IsOpen (K' : Set ↥d.G)) (hf : f ∈ D.preFix K') : D.toFun f ∈ D.smoothSpace :=
  ⟨(D.toFun_mem f).1, K', ho, fun x _ hk => D.toFun_mul_of_mem_preFix hf x hk⟩

/-- Two smooth induced functions are fixed by a common compact open subgroup. -/
theorem exists_mem_preFix (f f' : D.Pre) (hf : D.toFun f ∈ D.smoothSpace)
    (hf' : D.toFun f' ∈ D.smoothSpace) : ∃ K' : Subgroup ↥d.G, IsOpen (K' : Set ↥d.G) ∧
      f ∈ D.preFix K' ∧ f' ∈ D.preFix K' := by
  obtain ⟨-, K₁, ho₁, h₁⟩ := hf
  obtain ⟨-, K₂, ho₂, h₂⟩ := hf'
  exact ⟨K₁ ⊓ K₂, ho₁.inter ho₂, D.mem_preFix_of_toFun f fun x k hk => h₁ x k hk.1,
    D.mem_preFix_of_toFun f' fun x k hk => h₂ x k hk.2⟩

/-- `P ∩ g K₀ g⁻¹`, as a subgroup of `P`. -/
def conjFix (K₀ : Subgroup ↥d.G) (g : ↥d.G) : Subgroup ↥D.P :=
  (K₀.comap (MulAut.conj g⁻¹).toMonoidHom).subgroupOf D.P

theorem mem_conjFix {K₀ : Subgroup ↥d.G} {g : ↥d.G} {q : ↥D.P} :
    q ∈ D.conjFix K₀ g ↔ g⁻¹ * (q : ↥d.G) * g ∈ K₀ := by
  simp [conjFix, Subgroup.mem_subgroupOf]

theorem isOpen_conjFix {K₀ : Subgroup ↥d.G} (hKo : IsOpen (K₀ : Set ↥d.G)) (g : ↥d.G) :
    IsOpen (D.conjFix K₀ g : Set ↥D.P) := by
  have : (D.conjFix K₀ g : Set ↥D.P) =
      (fun q : ↥D.P => g⁻¹ * (q : ↥d.G) * g) ⁻¹' (K₀ : Set ↥d.G) := by
    ext q
    exact D.mem_conjFix
  rw [this]
  exact hKo.preimage (by fun_prop)

theorem isCompact_conjFix {K₀ : Subgroup ↥d.G} (hKc : IsCompact (K₀ : Set ↥d.G)) (g : ↥d.G) :
    IsCompact (D.conjFix K₀ g : Set ↥D.P) := by
  have e : (D.conjFix K₀ g : Set ↥D.P) = Subtype.val ⁻¹'
      ((fun x : ↥d.G => g⁻¹ * x * g) ⁻¹' (K₀ : Set ↥d.G)) := by
    ext q
    exact D.mem_conjFix
  let h : ↥d.G ≃ₜ ↥d.G := (Homeomorph.mulLeft g⁻¹).trans (Homeomorph.mulRight g)
  have hc : IsCompact ((fun x : ↥d.G => g⁻¹ * x * g) ⁻¹' (K₀ : Set ↥d.G)) :=
    h.isCompact_preimage.2 hKc
  rw [e]
  exact (d.isClosed_whittB D.FW D.FV).isClosedEmbedding_subtypeVal.isCompact_preimage hc

/-- The image of `P ∩ g K₀ g⁻¹` in `M = P/U`, a compact open subgroup. -/
def leviFix (K₀ : Subgroup ↥d.G) (g : ↥d.G) : Subgroup (d.LeviQuot D.FW D.FV) :=
  (D.conjFix K₀ g).map (QuotientGroup.mk' _)

theorem isOpen_leviFix {K₀ : Subgroup ↥d.G} (hKo : IsOpen (K₀ : Set ↥d.G)) (g : ↥d.G) :
    IsOpen (D.leviFix K₀ g : Set (d.LeviQuot D.FW D.FV)) := by
  rw [leviFix, Subgroup.coe_map]
  exact QuotientGroup.isOpenMap_coe _ (D.isOpen_conjFix hKo g)

theorem isCompact_leviFix {K₀ : Subgroup ↥d.G} (hKc : IsCompact (K₀ : Set ↥d.G)) (g : ↥d.G) :
    IsCompact (D.leviFix K₀ g : Set (d.LeviQuot D.FW D.FV)) := by
  rw [leviFix, Subgroup.coe_map]
  exact (D.isCompact_conjFix hKc g).image continuous_quotient_mk'

/-- A `K₀`-fixed induced function takes values in `σ^{M ∩ g K₀ g⁻¹}` at `g` (Casselman 1995,
proof of Thm. 2.4.1(d)). -/
theorem toFun_mem_fixedSpace {K₀ : Subgroup ↥d.G} (hKo : IsOpen (K₀ : Set ↥d.G))
    (hKc : IsCompact (K₀ : Set ↥d.G)) {f : D.Pre} (hf : f ∈ D.preFix K₀) (g : ↥d.G) :
    D.toFun f g ∈ fixedSpace D.σ (D.leviFix K₀ g) := by
  rintro m ⟨q, hq, rfl⟩
  have hq' := D.mem_conjFix.1 hq
  have hδ : D.toIwasawaDecomp.delta q = 1 := by
    have := TauCeti.modularCharacter_eq_one_of_mem_of_isCompact (D.isCompact_conjFix hKc g) hq
    unfold IwasawaDecomp.delta
    exact (congrArg (fun x : NNReal => (x : ℝ)) this).trans NNReal.coe_one
  have h1 := D.apply_mul_of_mem (D.toFun_mem f) q g
  have h2 : (q : ↥d.G) * g = g * (g⁻¹ * (q : ↥d.G) * g) := by group
  rw [h2, D.toFun_mul_of_mem_preFix hf g hq', hδ, Real.sqrt_one, Complex.ofReal_one,
    one_smul] at h1
  exact h1.symm

/-- A smooth induced function takes values in `σ^∞`. -/
theorem toFun_mem_smoothVectors (f : D.Pre) {K' : Subgroup ↥d.G}
    (ho : IsOpen (K' : Set ↥d.G)) (hc : IsCompact (K' : Set ↥d.G)) (hf : f ∈ D.preFix K')
    (x : ↥d.G) : D.toFun f x ∈ smoothVectors D.σ :=
  fixedSpace_le_smoothVectors D.σ (D.isOpen_leviFix ho x) (D.toFun_mem_fixedSpace ho hc hf x)

/-- The `K'`-fixed induced functions as vectors of `i_P^G(σ)`. -/
theorem map_preFix_le (K' : Subgroup ↥d.G) : (D.preFix K').map
    (UniformSpace.Completion.toComplL : D.Pre →L[ℂ] D.Hil).toLinearMap ≤
      fixedSpace (d.parInd D) K' := by
  rintro _ ⟨f, hf, rfl⟩ k hk
  exact (D.rho_coe k f).trans (congrArg _ (hf k hk))

/-- A smooth induced function is a smooth vector of `i_P^G(σ)`. -/
theorem coe_mem_localSmoothVectors (f : D.Pre) (hf : D.toFun f ∈ D.smoothSpace) :
    (f : D.Hil) ∈ localSmoothVectors F (d.parInd D) := by
  rw [localSmoothVectors_of_isUltrametricDist]
  have h₀ := D.exists_mem_preFix f f hf hf
  obtain ⟨K', ho, h, -⟩ := h₀
  have hfix : (f : D.Hil) ∈ fixedSpace (d.parInd D) K' := fun k hk => by
    change D.rho k (f : D.Hil) = f
    rw [D.rho_coe, h k hk]
  exact fixedSpace_le_smoothVectors (d.parInd D) ho hfix

/-- **The `K₀`-fixed induced functions form a finite-dimensional space** when `σ` is admissible
(Casselman 1995, Thm. 2.4.1(d), p. 26 (proof p. 27), and §3.1, p. 32): such an `f` is
determined by its values at representatives of the finite set `K / (K ∩ K₀)` (`G = P K`), and
`f(g) ∈ σ^{M ∩ g K₀ g⁻¹}`. -/
theorem finiteDimensional_preFix (hσ : IsAdmissible D.σ) {K₀ : Subgroup ↥d.G}
    (hKo : IsOpen (K₀ : Set ↥d.G)) (hKc : IsCompact (K₀ : Set ↥d.G)) :
    FiniteDimensional ℂ (D.preFix K₀) := by
  let Q : Subgroup ↥D.K := K₀.subgroupOf D.K
  have hQ : IsOpen (Q : Set ↥D.K) := hKo.preimage continuous_subtypeVal
  have := Q.quotient_finite_of_isOpen hQ
  have := Fintype.ofFinite (↥D.K ⧸ Q)
  let r : ↥D.K ⧸ Q → ↥d.G := fun c => (c.out : ↥d.G)
  have hfin : ∀ c, FiniteDimensional ℂ ↥(fixedSpace D.σ (D.leviFix K₀ (r c))) := fun c =>
    hσ _ (D.isOpen_leviFix hKo _) (D.isCompact_leviFix hKc _)
  let Φ : D.preFix K₀ →ₗ[ℂ] ((c : ↥D.K ⧸ Q) → ↥(fixedSpace D.σ (D.leviFix K₀ (r c)))) :=
    { toFun := fun f c => ⟨D.toFun f (r c), D.toFun_mem_fixedSpace hKo hKc f.property (r c)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have hv : ∀ c, D.toFun f (r c) = 0 := fun c =>
      congrArg Subtype.val (congrFun hf c)
    apply Subtype.ext
    apply Subtype.ext
    funext x
    obtain ⟨p, hp, k, hk, rfl⟩ := D.mul_eq x
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul Q (⟨k, hk⟩ : ↥D.K)
    have hk' : k = r (QuotientGroup.mk ⟨k, hk⟩) * ((h : ↥D.K) : ↥d.G)⁻¹ := by
      simp only [r, hh, Subgroup.coe_mul, mul_inv_cancel_right]
    have hhK : ((h : ↥D.K) : ↥d.G)⁻¹ ∈ K₀ := K₀.inv_mem h.property
    change D.toFun f.val ((⟨p, hp⟩ : ↥D.P) * k) = 0
    rw [D.apply_mul_of_mem (D.toFun_mem f.val), hk', D.toFun_mul_of_mem_preFix f.property _ hhK, hv,
      map_zero, smul_zero]
  exact Module.Finite.of_injective Φ hΦ

/-- Right translation by a subgroup `K₀`, as a representation of `K₀` on the smooth induced
functions `D.smoothSpace`.  (On `D.Pre = ↥D.contSpace` the action is not smooth in general.) -/
def smoothTransRep (K₀ : Subgroup ↥d.G) : Representation ℂ ↥K₀ ↥D.smoothSpace where
  toFun k :=
    { toFun := fun f => ⟨fun x => f.val (x * k), D.rightTrans_mem k f.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f x
    exact congrArg f.val (mul_one x)
  map_mul' g h := by
    ext f x
    exact congrArg f.val (mul_assoc x g h).symm

theorem smoothTransRep_apply (K₀ : Subgroup ↥d.G) (k : ↥K₀) (f : ↥D.smoothSpace) (x : ↥d.G) :
    (D.smoothTransRep K₀ k f).val x = f.val (x * k) := rfl

instance isSmooth_smoothTransRep (K₀ : Subgroup ↥d.G) : (D.smoothTransRep K₀).IsSmooth where
  isOpen_stabilizer f := by
    obtain ⟨-, K', hK', i⟩ := f.property
    refine Subgroup.isOpen_mono (H₁ := K'.subgroupOf K₀) (fun k hk => ?_)
      (hK'.preimage continuous_subtypeVal)
    refine Representation.mem_stabilizer.2 (Subtype.ext ?_)
    funext x
    exact i x k hk

theorem mem_invariants_smoothTransRep {K₀ : Subgroup ↥d.G} {f : ↥D.smoothSpace} :
    f ∈ Representation.invariants (D.smoothTransRep K₀) ↔
      (Submodule.inclusion D.smoothSpace_le_contSpace f : D.Pre) ∈ D.preFix K₀ := by
  rw [Representation.mem_invariants]
  refine ⟨fun h k hk => Subtype.ext (congrArg (fun φ : ↥D.smoothSpace => φ.val) (h ⟨k, hk⟩)),
    fun h k => Subtype.ext (congrArg D.toFun (h k k.property))⟩

/-- **The `K₀`-fixed vectors of `i_P^G(σ)` lie in the closure of the image of the `K₀`-fixed
induced functions.** For `v` fixed, `⟨v, ·⟩` is constant on `K₀`-orbits, so it takes the
same value at a smooth `f` and at its average over `K₀` (`Representation.smoothAverage`), which is
`K₀`-fixed; hence the component of `v` orthogonal to that closure is orthogonal to the dense image
of `smoothSpace` (`ParIndData.dense_smoothSpace`). -/
theorem fixedSpace_parInd_le {K₀ : Subgroup ↥d.G} (hKc : IsCompact (K₀ : Set ↥d.G)) :
    fixedSpace (d.parInd D) K₀ ≤
      ((D.preFix K₀).map
        (UniformSpace.Completion.toComplL : D.Pre →L[ℂ] D.Hil).toLinearMap).topologicalClosure := by
  set ι : D.Pre →L[ℂ] D.Hil := UniformSpace.Completion.toComplL
  set j : ↥D.smoothSpace →ₗ[ℂ] D.Pre := Submodule.inclusion D.smoothSpace_le_contSpace
  set C := ((D.preFix K₀).map ι.toLinearMap).topologicalClosure
  have : CompactSpace ↥K₀ := isCompact_iff_compactSpace.1 hKc
  have hK : TauCeti.HasUnitProOrder ℂ ↥K₀ := TauCeti.hasUnitProOrder_of_algebra ℚ
  have hFfix : (D.preFix K₀).map ι.toLinearMap ≤ fixedSpace (d.parInd D) K₀ := by
    rintro _ ⟨f, hf, rfl⟩ k hk
    change D.rho k (f : D.Hil) = (f : D.Hil)
    rw [rho_coe, hf k hk]
  have hCfix : C ≤ fixedSpace (d.parInd D) K₀ :=
    Submodule.topologicalClosure_minimal _ hFfix ((d.parInd D).isClosed_fixedSpace K₀)
  intro v hv
  obtain ⟨y, hy, w, hw, rfl⟩ := C.exists_add_mem_mem_orthogonal v
  have hwfix : w ∈ fixedSpace (d.parInd D) K₀ := by
    have := (fixedSpace (d.parInd D) K₀).sub_mem hv (hCfix hy)
    have e : y + w - y = w := add_sub_cancel_left y w
    exact e ▸ this
  -- `⟨w, ι (j f)⟩ = 0` for every smooth `f`
  have hperp : ∀ f : ↥D.smoothSpace, inner ℂ w ((j f : D.Pre) : D.Hil) = 0 := by
    intro f
    let φ : ↥D.smoothSpace →ₗ[ℂ] ℂ := ((innerSL ℂ w).toLinearMap.comp ι.toLinearMap).comp j
    have hφ : ∀ k : ↥K₀, φ (D.smoothTransRep K₀ k f) = φ f := by
      intro k
      change inner ℂ w ((D.rightTransLin k (j f) : D.Pre) : D.Hil) =
        inner ℂ w ((j f : D.Pre) : D.Hil)
      rw [← rho_coe]
      have hwk : D.rho k w = w := hwfix k k.property
      conv_lhs => rw [← hwk]
      exact D.inner_rho k w ((j f : D.Pre) : D.Hil)
    have h1 := (D.smoothTransRep K₀).map_smoothAverage_of_forall_apply_eq hK φ hφ
    have hmem : ((j ((D.smoothTransRep K₀).smoothAverage hK f) : D.Pre) : D.Hil) ∈ C :=
      Submodule.le_topologicalClosure _ ⟨_, D.mem_invariants_smoothTransRep.1
        ((D.smoothTransRep K₀).smoothAverage_apply_mem_invariants hK f), rfl⟩
    have h2 : inner ℂ w ((j ((D.smoothTransRep K₀).smoothAverage hK f) : D.Pre) : D.Hil) = 0 :=
      Submodule.inner_left_of_mem_orthogonal hmem hw
    change φ _ = 0 at h2
    change φ f = 0
    rw [← h1]
    exact h2
  have hw0 : w = 0 := by
    have hall : ∀ x : D.Hil, inner ℂ w x = 0 := by
      have hcl : IsClosed {x : D.Hil | inner ℂ w x = 0} :=
        isClosed_eq (continuous_const.inner continuous_id) continuous_const
      have hsub : {u : D.Hil | ∃ f : D.Pre, D.toFun f ∈ D.smoothSpace ∧ (f : D.Hil) = u} ⊆
          {x : D.Hil | inner ℂ w x = 0} := by
        rintro _ ⟨f, hfs, rfl⟩
        exact hperp ⟨D.toFun f, hfs⟩
      intro x
      have hx : x ∈ closure {x : D.Hil | inner ℂ w x = 0} :=
        closure_mono hsub (D.dense_smoothSpace x)
      rwa [hcl.closure_eq] at hx
    exact inner_self_eq_zero.1 (hall w)
  rw [hw0, add_zero]
  exact hy

end GGPData.ParIndData

/-- **Admissibility of parabolic induction** (W. Casselman, *Introduction to the theory of
admissible representations of p-adic reductive groups*, 1995 notes, Thm. 2.4.1(d), p. 26, and §3.1,
p. 32: "If (σ, U) is admissible, then so is `i_P^G σ`"), for the unitary induction `i_P^G(σ)`: its
`K₀`-fixed vectors lie in the closure of the image of the `K₀`-fixed smooth induced functions
(`ParIndData.fixedSpace_parInd_le`), a finite-dimensional, hence closed, space
(`ParIndData.finiteDimensional_preFix`). -/
theorem GGPData.isAdmissible_parInd (D : d.ParIndData) (hσ : IsAdmissible D.σ) :
    IsAdmissible (d.parInd D) := by
  intro K₀ hKo hKc
  have := D.finiteDimensional_preFix hσ hKo hKc
  have hle := D.fixedSpace_parInd_le hKc
  rw [(Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq] at hle
  exact @Submodule.finiteDimensional_of_le _ _ _ _ _ _ _ (Module.Finite.map (D.preFix K₀) _) hle

end GSpinGGP
