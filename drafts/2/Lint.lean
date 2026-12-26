import Batteries.Linter
import TauCeti.Algebra.Category.EquivariantModuleCat.Basic
import TauCeti.Algebra.Category.EquivariantModuleCat.Induction
import TauCeti.Algebra.SkewMonoidAlgebra.Basic
open Lean Batteries.Linter

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let changed := #[`TauCeti.Algebra.Category.EquivariantModuleCat.Basic, `TauCeti.Algebra.Category.EquivariantModuleCat.Induction, `TauCeti.Algebra.SkewMonoidAlgebra.Basic].filterMap env.getModuleIdx?
  let decls := env.constants.map₁.fold (init := #[]) fun r name _ =>
    if (env.getModuleIdxFor? name).any changed.contains then r.push name else r
  let linters ← getChecks (slow := true) (runOnly := none) (runAlways := none)
  unless linters.size > 1 do throwError "the linters are not loaded"
  let results ← lintCore decls linters
  if results.any (!·.2.isEmpty) then
    logError (← formatLinterResults results decls (groupByFilename := false) "in the changed modules" true .medium linters.size)
