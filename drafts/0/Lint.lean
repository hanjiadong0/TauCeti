import Batteries.Linter
import TauCeti.Algebra.Polynomial.LinearFactor.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.AddInv
import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.NumberTheory.NumberField.CMField.SimpleExtension
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.WeilPolynomial.Basic
import TauCeti.NumberTheory.WeilPolynomial.FrobeniusAngle
import TauCeti.NumberTheory.WeilPolynomial.NumberField
import TauCeti.NumberTheory.WeilPolynomial.SplittingField
import TauCeti.NumberTheory.WeilPolynomial.SquareRoot
open Lean Batteries.Linter

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let changed := #[`TauCeti.Algebra.Polynomial.LinearFactor.Basic, `TauCeti.FieldTheory.IntermediateField.Adjoin.AddInv, `TauCeti.FieldTheory.IntermediateField.ScalarTower, `TauCeti.NumberTheory.NumberField.CMField.SimpleExtension, `TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield, `TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield, `TauCeti.NumberTheory.NumberField.InfinitePlace.Basic, `TauCeti.NumberTheory.WeilPolynomial.Basic, `TauCeti.NumberTheory.WeilPolynomial.FrobeniusAngle, `TauCeti.NumberTheory.WeilPolynomial.NumberField, `TauCeti.NumberTheory.WeilPolynomial.SplittingField, `TauCeti.NumberTheory.WeilPolynomial.SquareRoot].filterMap env.getModuleIdx?
  let decls := env.constants.map₁.fold (init := #[]) fun r name _ =>
    if (env.getModuleIdxFor? name).any changed.contains then r.push name else r
  let linters ← getChecks (slow := true) (runOnly := none) (runAlways := none)
  unless linters.size > 1 do throwError "the linters are not loaded"
  let results ← lintCore decls linters
  if results.any (!·.2.isEmpty) then
    logError (← formatLinterResults results decls (groupByFilename := false) "in the changed modules" true .medium linters.size)
