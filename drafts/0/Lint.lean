import Batteries.Linter
import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Inflation
import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Coaction
import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Colimit
import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Comparison
import TauCeti.GroupTheory.CrossedCocycle.Basic
import TauCeti.GroupTheory.CrossedCocycle.Functor
import TauCeti.GroupTheory.CrossedCocycle.Restriction.Coaction
import TauCeti.GroupTheory.CrossedCocycle.Restriction.Corepresentable
open Lean Batteries.Linter

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let changed := #[`TauCeti.Algebra.AlgebraicGroup.InvariantWord.Inflation, `TauCeti.Algebra.AlgebraicGroup.InvariantWord.Coaction, `TauCeti.Algebra.AlgebraicGroup.InvariantWord.Colimit, `TauCeti.Algebra.AlgebraicGroup.InvariantWord.Comparison, `TauCeti.GroupTheory.CrossedCocycle.Basic, `TauCeti.GroupTheory.CrossedCocycle.Functor, `TauCeti.GroupTheory.CrossedCocycle.Restriction.Coaction, `TauCeti.GroupTheory.CrossedCocycle.Restriction.Corepresentable].filterMap env.getModuleIdx?
  let decls := env.constants.map₁.fold (init := #[]) fun r name _ =>
    if (env.getModuleIdxFor? name).any changed.contains then r.push name else r
  let linters ← getChecks (slow := true) (runOnly := none) (runAlways := none)
  unless linters.size > 1 do throwError "the linters are not loaded"
  let results ← lintCore decls linters
  if results.any (!·.2.isEmpty) then
    logError (← formatLinterResults results decls (groupByFilename := false) "in the changed modules" true .medium linters.size)
