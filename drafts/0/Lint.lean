import Batteries.Linter
import TauCeti.Algebra.AddCircle
import TauCeti.Algebra.Algebra.Epi
import TauCeti.Algebra.BigOperators.Finset.ProductWeight
import TauCeti.Algebra.BrauerGroup.Division
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Division
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Index
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.WeilNumber.Basic
import TauCeti.NumberTheory.WeilNumber.BrauerClass
import TauCeti.NumberTheory.WeilNumber.Norm
import TauCeti.NumberTheory.WeilNumber.TateInvariant
import TauCeti.Order.Monotone.Basic
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Ideal.Span.Basic
import TauCeti.RingTheory.RamificationInertia.Basic
import TauCeti.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.RingTheory.UniqueFactorizationDomain.SubsetProduct
open Lean Batteries.Linter

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let changed := #[`TauCeti.Algebra.AddCircle, `TauCeti.Algebra.Algebra.Epi, `TauCeti.Algebra.BigOperators.Finset.ProductWeight, `TauCeti.Algebra.BrauerGroup.Division, `TauCeti.Algebra.Module.Torsion.Basic, `TauCeti.Analysis.Complex.NormSq, `TauCeti.Analysis.Convex.Function.Basic, `TauCeti.Analysis.Normed.Ring.Basic, `TauCeti.Analysis.Real.Sqrt, `TauCeti.Analysis.SpecialFunctions.Pow.Real, `TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop, `TauCeti.LinearAlgebra.Quotient.Basic, `TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Division, `TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Index, `TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula, `TauCeti.NumberTheory.NumberField.Ideal.IntegersRat, `TauCeti.NumberTheory.NumberField.InfinitePlace.Basic, `TauCeti.NumberTheory.NumberField.PrimeIdeal, `TauCeti.NumberTheory.WeilNumber.Basic, `TauCeti.NumberTheory.WeilNumber.BrauerClass, `TauCeti.NumberTheory.WeilNumber.Norm, `TauCeti.NumberTheory.WeilNumber.TateInvariant, `TauCeti.Order.Monotone.Basic, `TauCeti.RingTheory.DedekindDomain.Ideal.Basic, `TauCeti.RingTheory.Ideal.LiesOver, `TauCeti.RingTheory.Ideal.Maps, `TauCeti.RingTheory.Ideal.Span.Basic, `TauCeti.RingTheory.RamificationInertia.Basic, `TauCeti.RingTheory.UniqueFactorizationDomain.NormalizedFactors, `TauCeti.RingTheory.UniqueFactorizationDomain.SubsetProduct].filterMap env.getModuleIdx?
  let decls := env.constants.map₁.fold (init := #[]) fun r name _ =>
    if (env.getModuleIdxFor? name).any changed.contains then r.push name else r
  let linters ← getChecks (slow := true) (runOnly := none) (runAlways := none)
  unless linters.size > 1 do throwError "the linters are not loaded"
  let results ← lintCore decls linters
  if results.any (!·.2.isEmpty) then
    logError (← formatLinterResults results decls (groupByFilename := false) "in the changed modules" true .medium linters.size)
