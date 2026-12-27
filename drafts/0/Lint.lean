import Batteries.Linter
import TauCeti.AlgebraicGeometry.WeilDivisor.OrbitPullback
import TauCeti.AlgebraicGeometry.WeilDivisor.Action
import TauCeti.AlgebraicGeometry.WeilDivisor.BasepointChange
import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Common
import TauCeti.AlgebraicGeometry.WeilDivisor.Content
import TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum
import TauCeti.AlgebraicGeometry.WeilDivisor.Order
import TauCeti.AlgebraicGeometry.WeilDivisor.PicZeroQuotient
import TauCeti.AlgebraicGeometry.WeilDivisor.PositiveNegativeFixedDegree
import TauCeti.AlgebraicGeometry.WeilDivisor.Sigma
import TauCeti.AlgebraicGeometry.WeilDivisor.Union
import TauCeti.AlgebraicGeometry.WeilDivisor.AbelJacobi.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.AbelJacobi.DegreeSplitting
import TauCeti.AlgebraicGeometry.WeilDivisor.AbelJacobi.FiniteSum
import TauCeti.AlgebraicGeometry.WeilDivisor.AbelJacobi.FixedDegree
import TauCeti.AlgebraicGeometry.WeilDivisor.AbelJacobi.LinearSystem
import TauCeti.AlgebraicGeometry.WeilDivisor.AbelJacobi.Quotient
import TauCeti.AlgebraicGeometry.WeilDivisor.Dedekind.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Dedekind.ClassGroup
import TauCeti.AlgebraicGeometry.WeilDivisor.Dedekind.Ramification
import TauCeti.AlgebraicGeometry.WeilDivisor.Dedekind.RelNorm
import TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Order
import TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Splitting
import TauCeti.AlgebraicGeometry.WeilDivisor.Degree.ZeroGenerators
import TauCeti.AlgebraicGeometry.WeilDivisor.FixedDegree.Addition
import TauCeti.AlgebraicGeometry.WeilDivisor.FixedDegree.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.FixedDegree.Subtraction
import TauCeti.AlgebraicGeometry.WeilDivisor.FractionalIdealDivisor.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.FractionalIdealDivisor.Effectivity
import TauCeti.AlgebraicGeometry.WeilDivisor.FractionalIdealDivisor.NthRoot
import TauCeti.AlgebraicGeometry.WeilDivisor.LinearSystem.Addition
import TauCeti.AlgebraicGeometry.WeilDivisor.LinearSystem.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.LinearSystem.FixedPart
import TauCeti.AlgebraicGeometry.WeilDivisor.LinearSystem.Monotone
import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Congr
import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Kernel
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Abel
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.BaseIdeal
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.CanonicalEvaluation
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Displacement
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.DivisorialValuation
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.EulerCharacteristic
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.GenusOne
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Germ
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.GlobalGeneration
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.IdealSheaf
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Interpolation
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Invertible
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.LinearEquivalence
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.LineBundle
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.LocallyPrincipal
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.LocalTriviality
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Picard
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PicZero
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Place
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PointSeparation
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Restriction
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.SerreDuality
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Sheaf
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.TensorProduct
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.ZeroLocus
import TauCeti.AlgebraicGeometry.WeilDivisor.AbelJacobi.Sum.BasepointChange
import TauCeti.AlgebraicGeometry.WeilDivisor.AbelJacobi.Sum.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Image.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Image.Splitting
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Cartier.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Cartier.Inverse
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Degree.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Degree.Two
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PrincipalParts.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PrincipalParts.Cohomology
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PrincipalParts.FirstCohomology
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PrincipalParts.MayerVietoris
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PrincipalParts.Naturality
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PrincipalParts.Repartition
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PrincipalParts.RepartitionCohomology
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.ResidueSequence.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.ResidueSequence.Point
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Space
open Lean Batteries.Linter

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let changed := #[`TauCeti.AlgebraicGeometry.WeilDivisor.OrbitPullback].filterMap env.getModuleIdx?
  let decls := env.constants.map₁.fold (init := #[]) fun r name _ =>
    if (env.getModuleIdxFor? name).any changed.contains then r.push name else r
  let linters ← getChecks (slow := true) (runOnly := none) (runAlways := none)
  unless linters.size > 1 do throwError "the linters are not loaded"
  let results ← lintCore decls linters
  if results.any (!·.2.isEmpty) then
    logError (← formatLinterResults results decls (groupByFilename := false) "in the changed modules" true .medium linters.size)
