import Lean

/-!
Compares the statement of `local_ggp` in `GSpinGGP/Main.lean` with its restatement in
`GSpinGGP/Challenge.lean`. The two modules declare the same name, so each is loaded into an
environment of its own. Fails if the types or universe parameters differ, or if an axiom listed in
`scripts/main-axioms.txt` is not available in the second module (the kernel re-check needs them
there). Used by `scripts/check-assumptions.sh`; both modules must be built.
-/

open Lean

/-- Universe parameters and type of `GSpinGGP.local_ggp` in `env`. -/
def statementIn (env : Environment) : IO (List Name × Expr) := do
  let some (.thmInfo info) := env.find? `GSpinGGP.local_ggp
    | throw <| .userError "there is no theorem GSpinGGP.local_ggp"
  return (info.levelParams, info.type)

run_cmd do
  let main ← importModules #[{ module := `GSpinGGP.Main }] {}
  let challenge ← importModules #[{ module := `GSpinGGP.Challenge }] {}
  unless (← statementIn main) == (← statementIn challenge) do
    throwError "the statement of GSpinGGP.local_ggp in GSpinGGP/Main.lean differs from the one in \
      GSpinGGP/Challenge.lean"
  for line in ← IO.FS.lines "scripts/main-axioms.txt" do
    unless line.isEmpty || challenge.contains line.toName do
      throwError "GSpinGGP/Challenge.lean does not import the module of the axiom {line}"
  logInfo "STATEMENT_MATCHES"
