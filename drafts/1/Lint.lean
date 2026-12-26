import Batteries.Linter
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Proper
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Adic
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.AnalyticLocus
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.OpenMap
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.PlusWeaklyFiniteType
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Section
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Separated
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.TargetLocally
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.WeaklyFiniteType
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Etale.Diagonal
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Etale.Section
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Cancellation
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Etale
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.QuasiFinite
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Section
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.FinitePresentation.Cancel
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.FinitePresentation.Chart
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.FinitePresentation.Comparison
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.FiniteType.Chart
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Universally.Closed
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Universally.Homeomorphism
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Universally.Specializing
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Universally.Topologically
open Lean Batteries.Linter

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let changed := #[`TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Proper].filterMap env.getModuleIdx?
  let decls := env.constants.map₁.fold (init := #[]) fun r name _ =>
    if (env.getModuleIdxFor? name).any changed.contains then r.push name else r
  let linters ← getChecks (slow := true) (runOnly := none) (runAlways := none)
  unless linters.size > 1 do throwError "the linters are not loaded"
  let results ← lintCore decls linters
  if results.any (!·.2.isEmpty) then
    logError (← formatLinterResults results decls (groupByFilename := false) "in the changed modules" true .medium linters.size)
