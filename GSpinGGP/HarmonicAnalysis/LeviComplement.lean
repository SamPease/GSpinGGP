/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import GSpinGGP.Foundations.OpenQuotientSection

/-!
# The projection onto a complement of a normal subgroup

General group theory used for Levi subgroups (`GGP/LeviSubgroup.lean`).  If `H` is a complement
of a normal subgroup `N` of `G`
(Mathlib's `Subgroup.IsComplement'`), every `g` is `h n` uniquely, and `g ↦ h` is a
homomorphism `G →* H` (`Subgroup.IsComplement'.proj`, through Mathlib's
`Subgroup.IsComplement'.QuotientMulEquiv : G ⧸ N ≃* H`).  For topological groups this
homomorphism is continuous as soon as `H` is σ-compact and `G ⧸ N` is locally compact and
Hausdorff (`Subgroup.IsComplement'.continuous_proj`): the bijection `H → G ⧸ N` is continuous,
hence open by the open mapping theorem (Mathlib's `MonoidHom.isOpenMap_of_sigmaCompact`).
For a parabolic subgroup `P = M U` of a `p`-adic group this is the continuity of `p ↦ m`.
-/

noncomputable section

open Topology

namespace Subgroup

variable {G : Type*} [Group G] {H N : Subgroup G}

/-- The complement element `h.QuotientMulEquiv q` represents the coset `q`. -/
theorem IsComplement'.mk_quotientMulEquiv [N.Normal] (h : H.IsComplement' N) (q : G ⧸ N) :
    (((h.QuotientMulEquiv q : H) : G) : G ⧸ N) = q :=
  h.quotientGroupMk_leftQuotientEquiv q

theorem IsComplement'.quotientMulEquiv_mk [N.Normal] (h : H.IsComplement' N) (x : H) :
    h.QuotientMulEquiv ((x : G) : G ⧸ N) = x := by
  rw [show ((x : G) : G ⧸ N) = h.QuotientMulEquiv.symm x from rfl, MulEquiv.apply_symm_apply]

/-- **The projection onto a complement**: for a complement `H` of a normal subgroup `N`,
`g = h n ↦ h`. -/
def IsComplement'.proj [N.Normal] (h : H.IsComplement' N) : G →* H :=
  h.QuotientMulEquiv.toMonoidHom.comp (QuotientGroup.mk' N)

theorem IsComplement'.proj_mul [N.Normal] (h : H.IsComplement' N) (x : H) {n : G} (hn : n ∈ N) :
    h.proj ((x : G) * n) = x := by
  rw [proj, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    show (((x : G) * n : G) : G ⧸ N) = ((x : G) : G ⧸ N) from
      QuotientGroup.eq.mpr (by simpa using hn)]
  exact h.quotientMulEquiv_mk x

theorem IsComplement'.proj_coe [N.Normal] (h : H.IsComplement' N) (x : H) : h.proj x = x := by
  simpa using h.proj_mul x N.one_mem

theorem IsComplement'.proj_eq_one [N.Normal] (h : H.IsComplement' N) {n : G} (hn : n ∈ N) :
    h.proj n = 1 := by
  simpa using h.proj_mul 1 hn

/-- `g = proj(g) · n` with `n ∈ N`. -/
theorem IsComplement'.inv_proj_mul_mem [N.Normal] (h : H.IsComplement' N) (g : G) :
    ((h.proj g : H) : G)⁻¹ * g ∈ N :=
  QuotientGroup.eq.mp (h.mk_quotientMulEquiv (g : G ⧸ N))

/-- **The projection attached to a section**: a homomorphism `s : M → G` meeting the normal subgroup
`N` trivially and with `s(M) N = G` gives the projection `G → M` with kernel `N`. -/
def projOfSection {M : Type*} [Group M] (N : Subgroup G) [N.Normal] (s : M →* G)
    (h1 : ∀ x, s x ∈ N → x = 1) (h2 : ∀ p, ∃ x, (s x)⁻¹ * p ∈ N) : G →* M :=
  (MulEquiv.ofBijective ((QuotientGroup.mk' N).comp s)
    ⟨(injective_iff_map_eq_one _).2 fun x hx => h1 x ((QuotientGroup.eq_one_iff _).1 hx),
      fun q => q.inductionOn fun p => (h2 p).imp fun _ => QuotientGroup.eq.2⟩).symm.toMonoidHom.comp
    (QuotientGroup.mk' N)

theorem projOfSection_eq_iff {M : Type*} [Group M] [N.Normal] {s : M →* G}
    (h1 : ∀ x, s x ∈ N → x = 1) (h2 : ∀ p, ∃ x, (s x)⁻¹ * p ∈ N) {p : G} {x : M} :
    projOfSection N s h1 h2 p = x ↔ (s x)⁻¹ * p ∈ N := by
  rw [projOfSection, MonoidHom.comp_apply]
  exact (MulEquiv.symm_apply_eq _).trans (eq_comm.trans QuotientGroup.eq)

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The projection onto a complement is continuous** when `H` is σ-compact and `G ⧸ N` is a
locally compact Hausdorff space: the inclusion of `H` is a continuous section
(`GSpinGGP.isOpenQuotientMap_of_section`, by the open mapping theorem). -/
theorem IsComplement'.continuous_proj [N.Normal] (h : H.IsComplement' N) [SigmaCompactSpace H]
    [LocallyCompactSpace (G ⧸ N)] [T2Space (G ⧸ N)] : Continuous h.proj := by
  have hk : h.proj.ker = N := by
    ext g
    exact ⟨fun hg => by simpa [MonoidHom.mem_ker.1 hg] using h.inv_proj_mul_mem g, h.proj_eq_one⟩
  have : LocallyCompactSpace (G ⧸ h.proj.ker) := by rw [hk]; infer_instance
  exact (GSpinGGP.isOpenQuotientMap_of_section h.proj H.subtype continuous_subtypeVal h.proj_coe
    (by rw [hk]; exact QuotientGroup.t1Space_iff.1 inferInstance)).continuous

end Subgroup
