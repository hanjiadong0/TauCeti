import Batteries.Linter
import TauCeti.AlgebraicGeometry.PerfectoidSpace.TiltingHomeomorphism
import TauCeti.FieldTheory.Perfect
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.SpanSingleton
import TauCeti.RingTheory.AdicCompletion.ValuationRing
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfectoid.Integral.ValuationLift
import TauCeti.RingTheory.Valuation.Continuous.ExtendOfPowMulMem
import TauCeti.RingTheory.Valuation.ResidueField
open Lean Batteries.Linter

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let changed := #[`TauCeti.AlgebraicGeometry.PerfectoidSpace.TiltingHomeomorphism, `TauCeti.FieldTheory.Perfect, `TauCeti.RingTheory.AdicCompletion.Algebra, `TauCeti.RingTheory.AdicCompletion.SpanSingleton, `TauCeti.RingTheory.AdicCompletion.ValuationRing, `TauCeti.RingTheory.Perfect.Basic, `TauCeti.RingTheory.Perfectoid.Integral.ValuationLift, `TauCeti.RingTheory.Valuation.Continuous.ExtendOfPowMulMem, `TauCeti.RingTheory.Valuation.ResidueField].filterMap env.getModuleIdx?
  let decls := env.constants.map₁.fold (init := #[]) fun r name _ =>
    if (env.getModuleIdxFor? name).any changed.contains then r.push name else r
  let linters ← getChecks (slow := true) (runOnly := none) (runAlways := none)
  unless linters.size > 1 do throwError "the linters are not loaded"
  let results ← lintCore decls linters
  if results.any (!·.2.isEmpty) then
    logError (← formatLinterResults results decls (groupByFilename := false) "in the changed modules" true .medium linters.size)
