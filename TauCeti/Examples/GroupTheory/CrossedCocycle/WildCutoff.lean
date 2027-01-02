/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.GroupTheory.CrossedCocycle.WildCutoff

/-!
# Examples for the wild cutoff

Let `c` be a crossed cocycle of `Γ` for an action through `η : Γ → Q`. Its wild cutoff in a subgroup
`P` consists of the elements of `P` at which both `c` and `η` are trivial
(`TauCeti.CrossedCocycle.wildCutoff`). The examples show that no part of this definition can be
changed.

## Main results

* `TauCeti.Examples.WildCutoff.wildCutoff_one_id`: `ker η` cannot be replaced by the kernel of the
  action.
* `TauCeti.Examples.WildCutoff.wildCutoff_ofId`: the condition `c γ = 1` cannot be omitted.
* `TauCeti.Examples.WildCutoff.wildCutoff_eq_self_of_subsingleton`: for trivial `Q` and trivial
  values the wild cutoff is `P`.
* `TauCeti.Examples.WildCutoff.swap_smul_one_apply_ne_one` and
  `TauCeti.Examples.WildCutoff.wildCutoff_swap_smul_one`: the condition `c γ = 1` alone is not
  invariant under gauge, but the wild cutoff is.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Remark VIII.1.2 and the proof of Theorem VIII.1.3.
-/

public section

namespace TauCeti.Examples.WildCutoff

open CrossedCocycle

variable {Γ H Q : Type*} [Group Γ] [Group H] [Group Q]

/-- For `η` the identity of `Q`, the wild cutoff of the unit cocycle is trivial, for each action.
For the trivial action the kernel of the action is `Q`. So `ker η` in the definition cannot be
replaced by the kernel of the action. -/
theorem wildCutoff_one_id (β : Q →* MulAut H) (P : Subgroup Q) :
    (1 : CrossedCocycle (β.comp (MonoidHom.id Q))).wildCutoff P = ⊥ := by
  simp

/-- The identity of `Γ` as a crossed cocycle, for the action through the trivial group. -/
def ofId (Γ : Type*) [Group Γ] :
    CrossedCocycle ((1 : Unit →* MulAut Γ).comp (1 : Γ →* Unit)) where
  toFun := id
  map_mul' _ _ := by simp

/-- The identity cocycle takes the value `γ` at `γ`. -/
theorem ofId_apply (γ : Γ) : ofId Γ γ = γ :=
  (rfl)

/-- For trivial `Q`, the wild cutoff of the identity cocycle is trivial, but `P ⊓ ker η` is `P`. So
the condition on the cocycle in the definition cannot be omitted. -/
theorem wildCutoff_ofId (P : Subgroup Γ) : (ofId Γ).wildCutoff P = ⊥ := by
  ext γ
  simp only [mem_wildCutoff, ofId_apply, Subgroup.mem_bot]
  exact ⟨fun h ↦ h.2.1, by rintro rfl; exact ⟨P.one_mem, rfl, by simp⟩⟩

/-- For trivial `Q` and trivial values, the wild cutoff in `P` is `P`. -/
theorem wildCutoff_eq_self_of_subsingleton [Subsingleton H] [Subsingleton Q] {β : Q →* MulAut H}
    {η : Γ →* Q} (c : CrossedCocycle (β.comp η)) (P : Subgroup Γ) : c.wildCutoff P = P := by
  ext γ
  simp [mem_wildCutoff, Subsingleton.elim (c γ) 1, Subsingleton.elim (η γ) 1]

/-- The unit cocycle of `S₃` for the conjugation action, through the identity of `S₃`. -/
-- An abbreviation, so that the lemmas on the unit cocycle apply to it.
abbrev unitCocycle :
    CrossedCocycle ((MulAut.conj : Equiv.Perm (Fin 3) →* _).comp (MonoidHom.id _)) :=
  1

/-- Gauge by `(0 1)` makes the unit cocycle of `S₃` nontrivial at `(1 2)`. So the set of the
elements at which a cocycle is trivial is not invariant under gauge. -/
theorem swap_smul_one_apply_ne_one :
    (Equiv.swap (0 : Fin 3) 1 • unitCocycle) (Equiv.swap 1 2) ≠ 1 := by
  simp only [CrossedCocycle.smul_apply, CrossedCocycle.one_apply, MonoidHom.comp_apply,
    MonoidHom.id_apply, MulAut.conj_apply]
  decide

/-- The wild cutoff of the unit cocycle of `S₃` stays trivial after gauge by `(0 1)`. -/
theorem wildCutoff_swap_smul_one (P : Subgroup (Equiv.Perm (Fin 3))) :
    (Equiv.swap (0 : Fin 3) 1 • unitCocycle).wildCutoff P = ⊥ :=
  (wildCutoff_smul _ _ P).trans (wildCutoff_one_id _ P)

end TauCeti.Examples.WildCutoff
