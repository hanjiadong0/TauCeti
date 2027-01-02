/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.ClosedImmersion.LocallyClosed

import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.ClosedImmersion.Restrict

/-!
# The identity and open immersions of adic spaces as immersions

Both notions of immersion contain the basic examples: the identity of an adic space is a closed
immersion, and an open immersion into an adic space is a locally closed immersion.

Around each point of an adic space there is a complete affinoid open, over which the identity is
induced by the identity of its Huber pair, a quotient mapping.

## Main results

* `TauCeti.PreAdicSpace.isClosedImmersion_id`: the identity of an adic space is a closed immersion.
* `TauCeti.PreAdicSpace.isLocallyClosedImmersion_of_isOpenImmersion`: an open immersion into an
  adic space is a locally closed immersion.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), (1.4.1).
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

namespace TauCeti.PreAdicSpace

open Huber ValuationSpectrum CompleteAffinoidOpen

universe u

variable {X Y : PreAdicSpace.{u}}

/-- **The identity of an adic space is a closed immersion.** -/
theorem isClosedImmersion_id (hX : isAdic X) : IsClosedImmersion (𝟙 X) := by
  choose C hC using CompleteAffinoidOpen.exists_mem_range_hom_base hX.isLocallyAffinoid hX.isSheafy
  refine IsClosedImmersion.of_iSup_eq_top
    (fun x ↦ ⟨Set.range (C x).hom.base, (C x).hom.isOpenEmbedding.isOpen_range⟩)
    (eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hC x⟩) fun x ↦ ?_
  -- over the chart `C x`, the identity is induced by the identity of the Huber pair of `C x`
  refine (Hom.prop_restrictPreimage_iff_of_isOpenImmersion (𝟙 X) _ (@IsClosedImmersion.{u})
    ((C x).pairComap (C x) (Pair.Hom.id _)) (C x).hom (C x).hom rfl ?_ ?_).mpr ?_
  · ext y
    rw [Set.mem_preimage, PreAdicSpace.id_base_apply, Opens.coe_mk]
  · rw [pairComap, presentationLimitPreAdicSpacePairComap_id, Category.id_comp, Category.comp_id]
  · rw [pairComap, presentationLimitPreAdicSpacePairComap_def]
    exact isClosedImmersion_presentationLimitPreAdicSpaceComap_of_isQuotientMapping (C x).pair
      (C x).pairOfDefinition (C x).le_plus (C x).pairOfDefinition (C x).le_plus _
      (Pair.Hom.isQuotientMapping_id _)
      (isClosed_singleton.preimage (Pair.Hom.id (C x).pair).continuous_toRingHom) (C x).isSheaf

/-- **Open immersions into an adic space are locally closed immersions.** -/
theorem isLocallyClosedImmersion_of_isOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f]
    (hX : isAdic X) : IsLocallyClosedImmersion f :=
  (isLocallyClosedImmersion_iff_exists_comp f).mpr
    ⟨X, 𝟙 X, f, isClosedImmersion_id hX, inferInstance, Category.id_comp f⟩

end TauCeti.PreAdicSpace
