import Batteries.Linter
import TauCeti.Algebra.Category.GradedModuleCat.ChainConditions
import TauCeti.Algebra.Category.ModuleCat.End
import TauCeti.Algebra.Category.ModuleCat.Subobject
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.CategoryTheory.Abelian.MonodromyFiltration
import TauCeti.CategoryTheory.Abelian.Subobject.ExactFunctor
import TauCeti.CategoryTheory.Subobject.FullSubcategory
import TauCeti.CategoryTheory.Subobject.Functor
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.End.Exp
import TauCeti.LinearAlgebra.End.LocallyNilpotent.Commute
import TauCeti.LinearAlgebra.End.MonodromyFiltration.Basic
import TauCeti.LinearAlgebra.End.MonodromyFiltration.Grading
import TauCeti.LinearAlgebra.End.MonodromyFiltration.Primitive
import TauCeti.LinearAlgebra.End.Prod
import TauCeti.LinearAlgebra.End.TensorProduct
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Semisimple
import TauCeti.NumberTheory.GaloisRepresentation.LocalMonodromyDatum.Purity
import TauCeti.NumberTheory.WeilNumber.GradedPure
import TauCeti.RingTheory.DividedPowers.Associative
import TauCeti.RingTheory.Nilpotent.Exp.Basic
import TauCeti.RingTheory.SimpleModule.Basic
open Lean Batteries.Linter

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let changed := #[`TauCeti.Algebra.Category.GradedModuleCat.ChainConditions, `TauCeti.Algebra.Category.ModuleCat.End, `TauCeti.Algebra.Category.ModuleCat.Subobject, `TauCeti.Algebra.Group.Semiconj, `TauCeti.Algebra.Homology.HomologicalComplex.Basic, `TauCeti.Algebra.Homology.ModuleCat.Basic, `TauCeti.CategoryTheory.Abelian.MonodromyFiltration, `TauCeti.CategoryTheory.Abelian.Subobject.ExactFunctor, `TauCeti.CategoryTheory.Subobject.FullSubcategory, `TauCeti.CategoryTheory.Subobject.Functor, `TauCeti.LinearAlgebra.End.Aeval, `TauCeti.LinearAlgebra.End.Exp, `TauCeti.LinearAlgebra.End.LocallyNilpotent.Commute, `TauCeti.LinearAlgebra.End.MonodromyFiltration.Basic, `TauCeti.LinearAlgebra.End.MonodromyFiltration.Grading, `TauCeti.LinearAlgebra.End.MonodromyFiltration.Primitive, `TauCeti.LinearAlgebra.End.Prod, `TauCeti.LinearAlgebra.End.TensorProduct, `TauCeti.LinearAlgebra.Quotient.Basic, `TauCeti.LinearAlgebra.Semisimple, `TauCeti.NumberTheory.GaloisRepresentation.LocalMonodromyDatum.Purity, `TauCeti.NumberTheory.WeilNumber.GradedPure, `TauCeti.RingTheory.DividedPowers.Associative, `TauCeti.RingTheory.Nilpotent.Exp.Basic, `TauCeti.RingTheory.SimpleModule.Basic].filterMap env.getModuleIdx?
  let decls := env.constants.map₁.fold (init := #[]) fun r name _ =>
    if (env.getModuleIdxFor? name).any changed.contains then r.push name else r
  let linters ← getChecks (slow := true) (runOnly := none) (runAlways := none)
  unless linters.size > 1 do throwError "the linters are not loaded"
  let results ← lintCore decls linters
  if results.any (!·.2.isEmpty) then
    logError (← formatLinterResults results decls (groupByFilename := false) "in the changed modules" true .medium linters.size)
