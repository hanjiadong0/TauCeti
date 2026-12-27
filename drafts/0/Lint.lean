import Batteries.Linter
import TauCeti.LinearAlgebra.Eigenspace.AlgHom
import TauCeti.LinearAlgebra.Eigenspace.Aeval
import TauCeti.LinearAlgebra.Eigenspace.Anticommute
import TauCeti.LinearAlgebra.Eigenspace.BaseChange
import TauCeti.LinearAlgebra.Eigenspace.Binomial
import TauCeti.LinearAlgebra.Eigenspace.Character
import TauCeti.LinearAlgebra.Eigenspace.ClusterSpace
import TauCeti.LinearAlgebra.Eigenspace.Commute
import TauCeti.LinearAlgebra.Eigenspace.Comp
import TauCeti.LinearAlgebra.Eigenspace.ComplexStructure
import TauCeti.LinearAlgebra.Eigenspace.ConjugatePow
import TauCeti.LinearAlgebra.Eigenspace.ContinuousLinearMap
import TauCeti.LinearAlgebra.Eigenspace.CovectorPair
import TauCeti.LinearAlgebra.Eigenspace.CyclicRoots
import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import TauCeti.LinearAlgebra.Eigenspace.Det
import TauCeti.LinearAlgebra.Eigenspace.Diagonal
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.Eigenspace.Diagonalizable
import TauCeti.LinearAlgebra.Eigenspace.Dominant
import TauCeti.LinearAlgebra.Eigenspace.Dual
import TauCeti.LinearAlgebra.Eigenspace.Eventual
import TauCeti.LinearAlgebra.Eigenspace.Filtration
import TauCeti.LinearAlgebra.Eigenspace.Finite
import TauCeti.LinearAlgebra.Eigenspace.GeneralLinearGroup
import TauCeti.LinearAlgebra.Eigenspace.Idempotents
import TauCeti.LinearAlgebra.Eigenspace.IntCast
import TauCeti.LinearAlgebra.Eigenspace.Intertwining
import TauCeti.LinearAlgebra.Eigenspace.Involution
import TauCeti.LinearAlgebra.Eigenspace.Isolated
import TauCeti.LinearAlgebra.Eigenspace.JointEigenspace
import TauCeti.LinearAlgebra.Eigenspace.KernelChain
import TauCeti.LinearAlgebra.Eigenspace.Lmul
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.LinearAlgebra.Eigenspace.Nonneg
import TauCeti.LinearAlgebra.Eigenspace.Pairing
import TauCeti.LinearAlgebra.Eigenspace.PrimaryComponent
import TauCeti.LinearAlgebra.Eigenspace.Projectivization
import TauCeti.LinearAlgebra.Eigenspace.Quadratic
import TauCeti.LinearAlgebra.Eigenspace.Range
import TauCeti.LinearAlgebra.Eigenspace.RootProjection
import TauCeti.LinearAlgebra.Eigenspace.Scale
import TauCeti.LinearAlgebra.Eigenspace.ScaledConjugation
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Eigenspace.Separation
import TauCeti.LinearAlgebra.Eigenspace.SkewSwap
import TauCeti.LinearAlgebra.Eigenspace.Smul
import TauCeti.LinearAlgebra.Eigenspace.Split
import TauCeti.LinearAlgebra.Eigenspace.Trace
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.LinearAlgebra.Eigenspace.Triangularization
import TauCeti.LinearAlgebra.Eigenspace.Unipotent
import TauCeti.LinearAlgebra.Eigenspace.ZeroEndomorphism
import TauCeti.LinearAlgebra.Eigenspace.EigenPart.Basic
import TauCeti.LinearAlgebra.Eigenspace.EigenPart.Det
import TauCeti.LinearAlgebra.Eigenspace.EigenPart.Weights
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Adjoint
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.BaseChange
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.BlockImages
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Dual
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Finrank
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.FreeAlgebra
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Interpolation
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Involution
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Kolchin
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.MulLeftRight
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Nilpotent
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Range
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.TraceIdentity
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Transport
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Unipotent
import TauCeti.LinearAlgebra.Eigenspace.Split.Complex
import TauCeti.LinearAlgebra.Eigenspace.TensorProduct.Basic
import TauCeti.LinearAlgebra.Eigenspace.TensorProduct.Comm
import TauCeti.LinearAlgebra.Eigenspace.TensorProduct.Involution
import TauCeti.LinearAlgebra.Eigenspace.TensorProduct.JointEigenspace
import TauCeti.LinearAlgebra.Eigenspace.Weight.Filtration
import TauCeti.LinearAlgebra.Eigenspace.Weight.Pattern
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Normal.Basic
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Normal.Connected
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Normal.Finite
open Lean Batteries.Linter

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let changed := #[`TauCeti.LinearAlgebra.Eigenspace.AlgHom].filterMap env.getModuleIdx?
  let decls := env.constants.map₁.fold (init := #[]) fun r name _ =>
    if (env.getModuleIdxFor? name).any changed.contains then r.push name else r
  let linters ← getChecks (slow := true) (runOnly := none) (runAlways := none)
  unless linters.size > 1 do throwError "the linters are not loaded"
  let results ← lintCore decls linters
  if results.any (!·.2.isEmpty) then
    logError (← formatLinterResults results decls (groupByFilename := false) "in the changed modules" true .medium linters.size)
