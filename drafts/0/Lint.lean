import Batteries.Linter
import TauCeti.Algebra.Homology.ModuleCat.Decalage.BaseChange
import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic
import TauCeti.Algebra.Homology.ModuleCat.Decalage.Bockstein
import TauCeti.Algebra.Homology.ModuleCat.Decalage.Double
import TauCeti.Algebra.Homology.ModuleCat.Decalage.Localization
import TauCeti.Algebra.Homology.ModuleCat.Decalage.PrincipalComposition
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Category.ModuleCat.AdditiveClosure
import TauCeti.Algebra.Category.ModuleCat.AdicCompletion
import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.Algebra.Category.ModuleCat.Annihilated
import TauCeti.Algebra.Category.ModuleCat.Artinian
import TauCeti.Algebra.Category.ModuleCat.BalancedExtension
import TauCeti.Algebra.Category.ModuleCat.BaseChangeTwist
import TauCeti.Algebra.Category.ModuleCat.Basic
import TauCeti.Algebra.Category.ModuleCat.BiproductPower
import TauCeti.Algebra.Category.ModuleCat.Biproducts
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.CharacterModule
import TauCeti.Algebra.Category.ModuleCat.CoextendScalars
import TauCeti.Algebra.Category.ModuleCat.CofilteredLimits
import TauCeti.Algebra.Category.ModuleCat.Colimits
import TauCeti.Algebra.Category.ModuleCat.Connected
import TauCeti.Algebra.Category.ModuleCat.Devissage
import TauCeti.Algebra.Category.ModuleCat.DirectedUnion
import TauCeti.Algebra.Category.ModuleCat.DominantDimension
import TauCeti.Algebra.Category.ModuleCat.DualTensorIhom
import TauCeti.Algebra.Category.ModuleCat.End
import TauCeti.Algebra.Category.ModuleCat.Equivalence
import TauCeti.Algebra.Category.ModuleCat.EssentialQuotient
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
import TauCeti.Algebra.Category.ModuleCat.Filtration
import TauCeti.Algebra.Category.ModuleCat.FiniteGeneration
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.Algebra.Category.ModuleCat.Finsupp
import TauCeti.Algebra.Category.ModuleCat.ForgetCorepresentable
import TauCeti.Algebra.Category.ModuleCat.FreeFinite
import TauCeti.Algebra.Category.ModuleCat.FullSubcategory
import TauCeti.Algebra.Category.ModuleCat.FunctorCategory
import TauCeti.Algebra.Category.ModuleCat.Generator
import TauCeti.Algebra.Category.ModuleCat.HomCocycle
import TauCeti.Algebra.Category.ModuleCat.Indecomposable
import TauCeti.Algebra.Category.ModuleCat.Int
import TauCeti.Algebra.Category.ModuleCat.Invariants
import TauCeti.Algebra.Category.ModuleCat.Invertible
import TauCeti.Algebra.Category.ModuleCat.JordanHolder
import TauCeti.Algebra.Category.ModuleCat.Kernels
import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt
import TauCeti.Algebra.Category.ModuleCat.LaurentPolynomial
import TauCeti.Algebra.Category.ModuleCat.Lcomp
import TauCeti.Algebra.Category.ModuleCat.Length
import TauCeti.Algebra.Category.ModuleCat.Limits
import TauCeti.Algebra.Category.ModuleCat.Localization
import TauCeti.Algebra.Category.ModuleCat.Minimal
import TauCeti.Algebra.Category.ModuleCat.NatEnd
import TauCeti.Algebra.Category.ModuleCat.Noetherian
import TauCeti.Algebra.Category.ModuleCat.OfHom
import TauCeti.Algebra.Category.ModuleCat.Products
import TauCeti.Algebra.Category.ModuleCat.Pseudofunctor
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.Algebra.Category.ModuleCat.QuotSMulTop
import TauCeti.Algebra.Category.ModuleCat.Radical
import TauCeti.Algebra.Category.ModuleCat.Range
import TauCeti.Algebra.Category.ModuleCat.RatAddCircle
import TauCeti.Algebra.Category.ModuleCat.RealDescent
import TauCeti.Algebra.Category.ModuleCat.RegularDual
import TauCeti.Algebra.Category.ModuleCat.RelativeExact
import TauCeti.Algebra.Category.ModuleCat.Replete
import TauCeti.Algebra.Category.ModuleCat.RepresentationFinite
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Category.ModuleCat.RightBalancedExtension
import TauCeti.Algebra.Category.ModuleCat.Semisimple
import TauCeti.Algebra.Category.ModuleCat.SiftedColimits
import TauCeti.Algebra.Category.ModuleCat.Simple
import TauCeti.Algebra.Category.ModuleCat.SmulSequence
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
import TauCeti.Algebra.Category.ModuleCat.StablyFree
import TauCeti.Algebra.Category.ModuleCat.StandardLinear
import TauCeti.Algebra.Category.ModuleCat.Subobject
import TauCeti.Algebra.Category.ModuleCat.Telescope
import TauCeti.Algebra.Category.ModuleCat.TensorOverlap
import TauCeti.Algebra.Category.ModuleCat.Twist
import TauCeti.Algebra.Category.ModuleCat.ULift
import TauCeti.Algebra.Category.ModuleCat.ZModCoefficientSequence
open Lean Batteries.Linter

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let changed := #[`TauCeti.Algebra.Homology.ModuleCat.Decalage.BaseChange].filterMap env.getModuleIdx?
  let decls := env.constants.map₁.fold (init := #[]) fun r name _ =>
    if (env.getModuleIdxFor? name).any changed.contains then r.push name else r
  let linters ← getChecks (slow := true) (runOnly := none) (runAlways := none)
  unless linters.size > 1 do throwError "the linters are not loaded"
  let results ← lintCore decls linters
  if results.any (!·.2.isEmpty) then
    logError (← formatLinterResults results decls (groupByFilename := false) "in the changed modules" true .medium linters.size)
