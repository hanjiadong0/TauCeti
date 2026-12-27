import Batteries.Linter
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Coproducts
import TauCeti.RepresentationTheory.Smooth.CompactInduction.AlgebraicInduction
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Compact
import TauCeti.RepresentationTheory.Smooth.CompactInduction.FiniteKernel
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Mackey
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Projection
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Sections
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Transitivity
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Trivial
import TauCeti.RepresentationTheory.Smooth.CompactInduction.TwistedCoinvariants
import TauCeti.RepresentationTheory.Smooth.Abelian
import TauCeti.RepresentationTheory.Smooth.Admissible
import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.RepresentationTheory.Smooth.BaseChange
import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.RepresentationTheory.Smooth.Category
import TauCeti.RepresentationTheory.Smooth.CentralCharacter
import TauCeti.RepresentationTheory.Smooth.Character
import TauCeti.RepresentationTheory.Smooth.CoefficientChange
import TauCeti.RepresentationTheory.Smooth.CoeffTwist
import TauCeti.RepresentationTheory.Smooth.Coinvariants
import TauCeti.RepresentationTheory.Smooth.Colimits
import TauCeti.RepresentationTheory.Smooth.CompactInduction
import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
import TauCeti.RepresentationTheory.Smooth.CompactSupport
import TauCeti.RepresentationTheory.Smooth.CompletedGroupAlgebra
import TauCeti.RepresentationTheory.Smooth.DiscreteComparison
import TauCeti.RepresentationTheory.Smooth.Exact
import TauCeti.RepresentationTheory.Smooth.Exponent
import TauCeti.RepresentationTheory.Smooth.FinitelyGenerated
import TauCeti.RepresentationTheory.Smooth.FinitelyPresented
import TauCeti.RepresentationTheory.Smooth.GeneralizedSteinberg
import TauCeti.RepresentationTheory.Smooth.HyperplaneCocycles
import TauCeti.RepresentationTheory.Smooth.Induction
import TauCeti.RepresentationTheory.Smooth.Invariants
import TauCeti.RepresentationTheory.Smooth.Jacquet
import TauCeti.RepresentationTheory.Smooth.LocallyAdmissible
import TauCeti.RepresentationTheory.Smooth.LocallyConstant
import TauCeti.RepresentationTheory.Smooth.Projective
import TauCeti.RepresentationTheory.Smooth.Res
import TauCeti.RepresentationTheory.Smooth.Schur
import TauCeti.RepresentationTheory.Smooth.SliceDescent
import TauCeti.RepresentationTheory.Smooth.TorsionAdmissible
import TauCeti.RepresentationTheory.Smooth.TraceDistribution
import TauCeti.RepresentationTheory.Smooth.Transpose
import TauCeti.RepresentationTheory.Smooth.Twist
import TauCeti.RepresentationTheory.Rep.ChangeOfGroup
import TauCeti.RepresentationTheory.Rep.CoefficientChange
import TauCeti.RepresentationTheory.Rep.CoinvariantsTensor
import TauCeti.RepresentationTheory.Rep.Colimits
import TauCeti.RepresentationTheory.Rep.Dual
import TauCeti.RepresentationTheory.Rep.Flat
import TauCeti.RepresentationTheory.Rep.Free
import TauCeti.RepresentationTheory.Rep.FunctorCategory
import TauCeti.RepresentationTheory.Rep.HomologicalComplex
import TauCeti.RepresentationTheory.Rep.Ihom
import TauCeti.RepresentationTheory.Rep.InvariantsCoproducts
import TauCeti.RepresentationTheory.Rep.Kernel
import TauCeti.RepresentationTheory.Rep.LeftRegularTensor
import TauCeti.RepresentationTheory.Rep.OfDistribMulAction
import TauCeti.RepresentationTheory.Rep.OfMulAction
import TauCeti.RepresentationTheory.Rep.OfMulDistribMulAction
import TauCeti.RepresentationTheory.Rep.Prod
import TauCeti.RepresentationTheory.Rep.Projective
import TauCeti.RepresentationTheory.Rep.Subrepresentation
import TauCeti.RepresentationTheory.Rep.TensorInvariant
import TauCeti.RepresentationTheory.Rep.TensorShortExact
import TauCeti.RepresentationTheory.Rep.Trivial
import TauCeti.RepresentationTheory.Smooth.Induction.Coinvariants
import TauCeti.RepresentationTheory.Smooth.Induction.Exact
import TauCeti.RepresentationTheory.Smooth.Induction.GSp4
import TauCeti.RepresentationTheory.Smooth.Induction.Inflation
import TauCeti.RepresentationTheory.Smooth.Induction.Invariants
import TauCeti.RepresentationTheory.Smooth.Induction.KlingenLevel
import TauCeti.RepresentationTheory.Smooth.Induction.Parabolic
import TauCeti.RepresentationTheory.Smooth.Induction.Spherical
import TauCeti.RepresentationTheory.Smooth.Induction.Transitivity
open Lean Batteries.Linter

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let changed := #[`TauCeti.RepresentationTheory.Smooth.CompactInduction.Coproducts].filterMap env.getModuleIdx?
  let decls := env.constants.map₁.fold (init := #[]) fun r name _ =>
    if (env.getModuleIdxFor? name).any changed.contains then r.push name else r
  let linters ← getChecks (slow := true) (runOnly := none) (runAlways := none)
  unless linters.size > 1 do throwError "the linters are not loaded"
  let results ← lintCore decls linters
  if results.any (!·.2.isEmpty) then
    logError (← formatLinterResults results decls (groupByFilename := false) "in the changed modules" true .medium linters.size)
