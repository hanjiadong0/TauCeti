import Batteries.Linter
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.ContractedProduct.Cosets
import TauCeti.CategoryTheory.Sites.CosetSheaf.Action
import TauCeti.CategoryTheory.Sites.CosetSheaf.Basic
import TauCeti.CategoryTheory.Sites.CosetSheaf.Product
import TauCeti.CategoryTheory.Sites.CosetSheaf.Pullback
import TauCeti.CategoryTheory.Sites.CosetSheaf.Restriction
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Connecting
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.ContractedProduct
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.ExactSequence
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.H1
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.InvariantMorphism
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Map
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.PreTorsor
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Pullback
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Restrict
open Lean Batteries.Linter

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let changed := #[`TauCeti.CategoryTheory.Sites.NonabelianCohomology.ContractedProduct.Cosets].filterMap env.getModuleIdx?
  let decls := env.constants.map₁.fold (init := #[]) fun r name _ =>
    if (env.getModuleIdxFor? name).any changed.contains then r.push name else r
  let linters ← getChecks (slow := true) (runOnly := none) (runAlways := none)
  unless linters.size > 1 do throwError "the linters are not loaded"
  let results ← lintCore decls linters
  if results.any (!·.2.isEmpty) then
    logError (← formatLinterResults results decls (groupByFilename := false) "in the changed modules" true .medium linters.size)
