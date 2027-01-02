/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Instances.Int

/-!
# Open kernel and finite image: the hypotheses are necessary

A continuous homomorphism from a compact group to a `T₁` space has open kernel exactly when its
image is finite (`MonoidHom.isOpen_ker_iff_finite_range`). The two examples show that neither the
compactness of the source nor the `T₁` condition on the target can be omitted.

## Main results

* `TauCeti.Examples.OpenKernel.isOpen_ker_id_and_infinite_range`: the identity of the discrete group
  `ℤ` has open kernel and infinite image.
* `TauCeti.Examples.OpenKernel.finite_range_id_and_not_isOpen_ker`: the identity of `C₂` with the
  indiscrete topology is continuous with finite image, and its kernel is not open.
-/

public section

open Topology

namespace TauCeti.Examples.OpenKernel

/-- **Compactness is necessary.** The identity of the discrete group `ℤ` is continuous with open
kernel, and its image is infinite. -/
theorem isOpen_ker_id_and_infinite_range :
    Continuous (MonoidHom.id (Multiplicative ℤ)) ∧
      IsOpen ((MonoidHom.id (Multiplicative ℤ)).ker : Set (Multiplicative ℤ)) ∧
        (Set.range (MonoidHom.id (Multiplicative ℤ))).Infinite :=
  ⟨continuous_id, isOpen_discrete _, by simpa using Set.infinite_univ⟩

/-- **The `T₁` condition is necessary.** For the indiscrete topology on `C₂`, the identity is
continuous with finite image, and its kernel is not open. -/
theorem finite_range_id_and_not_isOpen_ker :
    Continuous[⊤, ⊤] (MonoidHom.id (Multiplicative (ZMod 2))) ∧
      (Set.range (MonoidHom.id (Multiplicative (ZMod 2)))).Finite ∧
        ¬ IsOpen[⊤] ((MonoidHom.id (Multiplicative (ZMod 2))).ker :
          Set (Multiplicative (ZMod 2))) := by
  refine ⟨continuous_top, Set.toFinite _, ?_⟩
  rw [TopologicalSpace.isOpen_top_iff]
  rintro (h | h)
  · exact h.le (one_mem _)
  · have : Multiplicative.ofAdd (1 : ZMod 2) = 1 := MonoidHom.mem_ker.1 (h.ge (Set.mem_univ _))
    revert this
    decide

end TauCeti.Examples.OpenKernel
