/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.GroupTheory.GroupAction.Involution
import TauCeti.GroupTheory.QuotientGroup.KerEquiv

/-!
# A crossed cocycle that does not descend

A crossed cocycle of `Γ` that is trivial on a normal subgroup `N` descends to `Γ ⧸ N` if the action
comes from an action of `Γ ⧸ N` (`TauCeti.CrossedCocycle.descend`). This condition on the action
cannot be omitted: the unit cocycle of `C₂` acting on `ℤ` by negation is trivial on `C₂`, but the
action does not come from the trivial group `C₂ ⧸ C₂`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Theorem VIII.1.3.
-/

public section

namespace TauCeti.Examples.CocycleDescent

/-- The action of `C₂ = ℤˣ` on `ℤ` by negation does not come from an action of `C₂ ⧸ C₂`. So no
crossed cocycle for this action descends to `C₂ ⧸ C₂`, although the unit cocycle is trivial on `C₂`.
-/
theorem not_exists_forall_mk_eq_zpowMulAut :
    ¬ ∃ α : ℤˣ ⧸ (⊤ : Subgroup ℤˣ) →* MulAut (Multiplicative ℤ),
      ∀ γ : ℤˣ, α γ = zpowMulAut (Multiplicative ℤ) γ := by
  rintro ⟨α, hα⟩
  have h : zpowMulAut (Multiplicative ℤ) (-1) = 1 :=
    QuotientGroup.le_ker_of_forall_eq hα (Subgroup.mem_top _)
  have h1 := congrArg Multiplicative.toAdd (DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ℤ)))
  simp at h1

end TauCeti.Examples.CocycleDescent
