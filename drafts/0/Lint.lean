import Batteries.Linter
import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Excursion
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Diagonal
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Map
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Representation
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Basic
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Comodule
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.NormalLift
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Projection
import TauCeti.Algebra.AlgebraicGroup.Hopf.LeftTranslation
import TauCeti.Algebra.AlgebraicGroup.Hopf.RestrictTranslation
import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Action
import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Inflation
import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Linear
import TauCeti.Algebra.AlgebraicGroup.Representation.Power.PointAction
import TauCeti.Algebra.AlgebraicGroup.Representation.Power.RegularRepresentation
import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Restriction
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic
import TauCeti.CategoryTheory.Monoidal.Functor.RepresentingPoint
import TauCeti.Examples.Algebra.AlgebraicGroup.Representation.Power.Excursion
open Lean Batteries.Linter

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let changed := #[`TauCeti.Algebra.AlgebraicGroup.Representation.Power.Excursion, `TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Diagonal, `TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Map, `TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct, `TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Representation, `TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Basic, `TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Comodule, `TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.NormalLift, `TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Projection, `TauCeti.Algebra.AlgebraicGroup.Hopf.LeftTranslation, `TauCeti.Algebra.AlgebraicGroup.Hopf.RestrictTranslation, `TauCeti.Algebra.AlgebraicGroup.Representation.Power.Action, `TauCeti.Algebra.AlgebraicGroup.Representation.Power.Inflation, `TauCeti.Algebra.AlgebraicGroup.Representation.Power.Linear, `TauCeti.Algebra.AlgebraicGroup.Representation.Power.PointAction, `TauCeti.Algebra.AlgebraicGroup.Representation.Power.RegularRepresentation, `TauCeti.Algebra.AlgebraicGroup.Representation.Power.Restriction, `TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic, `TauCeti.CategoryTheory.Monoidal.Functor.RepresentingPoint, `TauCeti.Examples.Algebra.AlgebraicGroup.Representation.Power.Excursion].filterMap env.getModuleIdx?
  let decls := env.constants.map₁.fold (init := #[]) fun r name _ =>
    if (env.getModuleIdxFor? name).any changed.contains then r.push name else r
  let linters ← getChecks (slow := true) (runOnly := none) (runAlways := none)
  unless linters.size > 1 do throwError "the linters are not loaded"
  let results ← lintCore decls linters
  if results.any (!·.2.isEmpty) then
    logError (← formatLinterResults results decls (groupByFilename := false) "in the changed modules" true .medium linters.size)
