import Batteries.Linter
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Idempotent
import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.Idempotent
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Analytification
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.ArchimedeanFiber
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.DirectLimit
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.GelfandTransform
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Int
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Normalization
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Rational
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.ResidueField
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.SpectralCompletion
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.SpectralFormula
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Units
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.WeightedLaurent
import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.BaseChange
import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.GaussNorm
import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.Ker
import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.Localization
import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.ResidueField
import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.Rpow
import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.Smoothing
import TauCeti.Analysis.Normed.Ring.ApproximateUnit
import TauCeti.Analysis.Normed.Ring.Approximation
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum
import TauCeti.Analysis.Normed.Ring.Commensurable
import TauCeti.Analysis.Normed.Ring.CompactMonoid
import TauCeti.Analysis.Normed.Ring.Completion
import TauCeti.Analysis.Normed.Ring.CoordinateIntegral
import TauCeti.Analysis.Normed.Ring.CyclicResultant
import TauCeti.Analysis.Normed.Ring.DirectLimit
import TauCeti.Analysis.Normed.Ring.DualNumber
import TauCeti.Analysis.Normed.Ring.Finite
import TauCeti.Analysis.Normed.Ring.Finsupp
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Normed.Ring.IntegralScalars
import TauCeti.Analysis.Normed.Ring.IsBounded
import TauCeti.Analysis.Normed.Ring.IteratedPower
import TauCeti.Analysis.Normed.Ring.LinearForms
import TauCeti.Analysis.Normed.Ring.Lipschitz
import TauCeti.Analysis.Normed.Ring.MaxSquare
import TauCeti.Analysis.Normed.Ring.Multiset
import TauCeti.Analysis.Normed.Ring.MulUnit
import TauCeti.Analysis.Normed.Ring.PowerComparison
import TauCeti.Analysis.Normed.Ring.PowerPerturbation
import TauCeti.Analysis.Normed.Ring.PowerRecursion
import TauCeti.Analysis.Normed.Ring.Primitive
import TauCeti.Analysis.Normed.Ring.Prod
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Analysis.Normed.Ring.SpectralCompletion
import TauCeti.Analysis.Normed.Ring.StableSequence
import TauCeti.Analysis.Normed.Ring.TwoSidedIdeal
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Normed.Ring.WeightedLaurent
import TauCeti.Analysis.Normed.Ring.WithAbs
open Lean Batteries.Linter

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let changed := #[`TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Idempotent, `TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.Idempotent].filterMap env.getModuleIdx?
  let decls := env.constants.map₁.fold (init := #[]) fun r name _ =>
    if (env.getModuleIdxFor? name).any changed.contains then r.push name else r
  let linters ← getChecks (slow := true) (runOnly := none) (runAlways := none)
  unless linters.size > 1 do throwError "the linters are not loaded"
  let results ← lintCore decls linters
  if results.any (!·.2.isEmpty) then
    logError (← formatLinterResults results decls (groupByFilename := false) "in the changed modules" true .medium linters.size)
