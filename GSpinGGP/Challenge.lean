import GSpinGGP.GGP.Triple
import GSpinGGP.Literature.BPJHatQuasiCharacter
import GSpinGGP.Literature.BPQuasiCharacter
import GSpinGGP.Literature.BPQuasiCharacterDecomp
import GSpinGGP.Literature.BPRegNilVanish
import GSpinGGP.Literature.BPThetaF
import GSpinGGP.Literature.Cartan
import GSpinGGP.Literature.GLParabolicInduction
import GSpinGGP.Literature.GLWhittaker
import GSpinGGP.Literature.GSpin
import GSpinGGP.Literature.GermUniqueLevi
import GSpinGGP.Literature.GxLift
import GSpinGGP.Literature.HarishChandra
import GSpinGGP.Literature.HarishChandraLevi
import GSpinGGP.Literature.HarishChandraXi
import GSpinGGP.Literature.InducedCharacter
import GSpinGGP.Literature.InducedOrbit
import GSpinGGP.Literature.Kottwitz
import GSpinGGP.Literature.Kottwitz1986
import GSpinGGP.Literature.KottwitzClay
import GSpinGGP.Literature.Localization
import GSpinGGP.Literature.Luo
import GSpinGGP.Literature.ParabolicInductionFiniteLength
import GSpinGGP.Literature.Plancherel
import GSpinGGP.Literature.RodierGLPart
import GSpinGGP.Literature.SmoothRepresentations
import GSpinGGP.Literature.SmoothRepresentationsLevi
import GSpinGGP.Literature.SpecialKIwasawa
import GSpinGGP.Literature.SquareIntegrableInduction
import GSpinGGP.Literature.Tits
import GSpinGGP.Literature.TraceFormula
import GSpinGGP.Literature.TxHarmonic
import GSpinGGP.Literature.TxUnimodular
import GSpinGGP.Literature.UnipotentXi
import GSpinGGP.Literature.Waldspurger
import GSpinGGP.Literature.WaldspurgerLie
import GSpinGGP.Literature.WaldspurgerLift
import GSpinGGP.Literature.WaldspurgerXi
import GSpinGGP.Literature.WavePacket
import GSpinGGP.Literature.WeylIntegration

/-!
# The statement of the main theorem, on its own

`GSpinGGP.local_ggp` restated word for word, without its proof. This is the *challenge* of the
kernel re-check (`scripts/kernel-recheck.sh`): `lake comparator` checks that the theorem `local_ggp`
proved in `GSpinGGP/Main.lean` has exactly this statement, uses only the permitted axioms, and is
accepted by Lean's kernel. The imports are the module that defines the objects of the statement, and
all of `GSpinGGP/Literature/`, because the comparator also compares the statements of the permitted
axioms.

This module declares the same name as `GSpinGGP/Main.lean`, so nothing imports it, not even the
library root. A change to the statement of `local_ggp` has to be made here as well:
`scripts/check-assumptions.sh` compares the two on every pull request.
-/

open GSpinGGP in
/-- The statement of `GSpinGGP.local_ggp` (`GSpinGGP/Main.lean`), where it is proved. -/
theorem GSpinGGP.local_ggp {F : Type} [NontriviallyNormedField F] [LocalField F]
    (ψ : NontrivialAddChar F) (d : GGPData F) (hqs : d.IsQuasiSplit) (IF : InnerFormSystem d)
    (P : TemperedPacketFamily d IF) :
    (∃! p : Σ α : IF.Idx, P.ι α, mult ψ (IF.data p.1) (P.rep p.1 p.2) = 1) ∧
    ∀ p : Σ α, P.ι α, mult ψ (IF.data p.1) (P.rep p.1 p.2) = 1 ∨
      mult ψ (IF.data p.1) (P.rep p.1 p.2) = 0 := by
  sorry
