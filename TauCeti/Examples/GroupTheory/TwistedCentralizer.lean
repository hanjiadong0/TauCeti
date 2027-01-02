/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.PUnit
public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.GroupTheory.WildInertialParameter.TwistedCentralizer

/-!
# A twisted centralizer that is not the ordinary centralizer

Let `W = S₃`, let `H` be the trivial group, and let `P` be all of `W`. The section `inr` of
`H ⋊ W → W` restricts to a wild inertial parameter `ρ` on `P`. The twisted centralizer of `ρ`
contains the value of `inr` at the transposition `(0 1)`. This value does not commute with
`ρ (1 2)`, so the ordinary centralizer of the image of `ρ` does not contain it.

## References

* R. Kurinczuk, D. Skodlerack, S. Stevens, *Endo-parameters for p-adic classical groups*,
  Invent. Math. 223 (2021), §1.21.
-/

public section

namespace TauCeti.Examples.TwistedCentralizer

open Equiv SemidirectProduct

/-- The wild inertial parameter on `P = S₃` given by the section `inr` of `1 ⋊ S₃ → S₃`. -/
def parameter : WildInertialParameter
    (rightHom : PUnit ⋊[(1 : Perm (Fin 3) →* MulAut PUnit)] Perm (Fin 3) →* Perm (Fin 3))
    (⊤ : Subgroup (Perm (Fin 3))).subtype :=
  .ofSection inr rightHom_comp_inr

@[simp]
theorem parameter_apply (p : (⊤ : Subgroup (Perm (Fin 3)))) :
    parameter p = inr (p : Perm (Fin 3)) :=
  WildInertialParameter.ofSection_apply inr rightHom_comp_inr p

/-- The value of the section at `(0 1)` lies in the twisted centralizer. -/
theorem inr_swap_mem_twistedCentralizer :
    inr (swap 0 1) ∈ parameter.toMonoidHom.twistedCentralizer rightHom :=
  MonoidHom.apply_mem_twistedCentralizer rightHom_comp_inr
    (WildInertialParameter.toMonoidHom_ofSection inr rightHom_comp_inr).symm _

/-- The value of the section at `(0 1)` does not commute with `ρ (1 2)`. -/
theorem not_commute_inr_swap : ¬ Commute (inr (swap 0 1)) (parameter ⟨swap 1 2, trivial⟩) := by
  rw [parameter_apply, commute_iff_eq, ← map_mul, ← map_mul, inr_injective.eq_iff]
  decide

/-- The ordinary centralizer of the image of `ρ` does not contain the value of the section at
`(0 1)`. -/
theorem inr_swap_notMem_centralizer_range :
    inr (swap 0 1) ∉ Subgroup.centralizer (Set.range parameter) := fun h ↦
  not_commute_inr_swap (Subgroup.mem_centralizer_iff.mp h _ ⟨⟨swap 1 2, trivial⟩, rfl⟩).symm

end TauCeti.Examples.TwistedCentralizer
