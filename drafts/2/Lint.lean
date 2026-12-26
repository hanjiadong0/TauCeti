import Batteries.Linter
import TauCeti.RingTheory.Isocrystal.PhiNGModule.Frobenius
import TauCeti.RingTheory.Isocrystal.PhiNGModule.WeilDeligne
import TauCeti.RingTheory.Isocrystal.PhiNGModule.Tensor
import TauCeti.RingTheory.Isocrystal.DecentBasis
import TauCeti.RingTheory.Isocrystal.Equiv
import TauCeti.RingTheory.Isocrystal.GeneralLinearGroup
import TauCeti.RingTheory.Isocrystal.MazurInequality
import TauCeti.RingTheory.Isocrystal.NewtonVector
import TauCeti.RingTheory.Isocrystal.PhiNGModule
import TauCeti.RingTheory.Isocrystal.SemistableComplex
import TauCeti.RingTheory.Isocrystal.StandardBlock
import TauCeti.Algebra.Group.Action.Basic
import TauCeti.Algebra.Group.Action.CyclicShift
import TauCeti.Algebra.Group.Action.End
import TauCeti.Algebra.Group.Action.Equidecomp
import TauCeti.Algebra.Group.Action.Equipartition
import TauCeti.Algebra.Group.Action.Faithful
import TauCeti.Algebra.Group.Action.LeftToRight
import TauCeti.Algebra.Group.Action.List
import TauCeti.Algebra.Group.Action.MulDistribMulAction
import TauCeti.Algebra.Group.Action.Opposite
import TauCeti.Algebra.Group.Action.Paradoxical
import TauCeti.Algebra.Group.Action.Pi
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.Group.Action.Quotient
import TauCeti.Algebra.Group.Action.ScalarAction
import TauCeti.Algebra.Group.Action.SemiconjBy
import TauCeti.Algebra.Group.Action.TotalSpace
import TauCeti.Algebra.Group.Action.TransportSquare
import TauCeti.Algebra.Group.Action.TwistedConj
import TauCeti.Algebra.Group.Action.WithOne
import TauCeti.RepresentationTheory.WeilDeligne.AlgebraicComposition
import TauCeti.RepresentationTheory.WeilDeligne.BaseChange
import TauCeti.RepresentationTheory.WeilDeligne.Basic
import TauCeti.RepresentationTheory.WeilDeligne.Crossed
import TauCeti.RepresentationTheory.WeilDeligne.Determinant
import TauCeti.RepresentationTheory.WeilDeligne.Exponential
import TauCeti.RepresentationTheory.WeilDeligne.FiniteInertia
import TauCeti.RepresentationTheory.WeilDeligne.InertialType
import TauCeti.RepresentationTheory.WeilDeligne.MonodromyUnique
import TauCeti.RepresentationTheory.WeilDeligne.Operations
import TauCeti.RepresentationTheory.WeilDeligne.Pure
import TauCeti.RepresentationTheory.WeilDeligne.Rescale
import TauCeti.RepresentationTheory.WeilDeligne.Restriction
import TauCeti.RepresentationTheory.WeilDeligne.Special
import TauCeti.RepresentationTheory.WeilDeligne.Subquotient
import TauCeti.RepresentationTheory.WeilDeligne.Unramified
import TauCeti.RepresentationTheory.WeilDeligne.WeightArray
open Lean Batteries.Linter

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let changed := #[`TauCeti.RingTheory.Isocrystal.PhiNGModule.Frobenius, `TauCeti.RingTheory.Isocrystal.PhiNGModule.WeilDeligne].filterMap env.getModuleIdx?
  let decls := env.constants.map₁.fold (init := #[]) fun r name _ =>
    if (env.getModuleIdxFor? name).any changed.contains then r.push name else r
  let linters ← getChecks (slow := true) (runOnly := none) (runAlways := none)
  unless linters.size > 1 do throwError "the linters are not loaded"
  let results ← lintCore decls linters
  if results.any (!·.2.isEmpty) then
    logError (← formatLinterResults results decls (groupByFilename := false) "in the changed modules" true .medium linters.size)
