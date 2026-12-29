/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.RepresentationTheory.Smooth.Invariants.Ext
import TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

/-!
# Infinite projective dimension at a cyclic quotient of a level subgroup

Let an open subgroup `U` of `G` admit a discrete finite cyclic quotient `Q` with compact
kernel of invertible pro-order in `A`. Positive even Ext from the coset representation
`A[G/U]` to a trivial module vanishes precisely when multiplication by `|Q|` on the module
is surjective. Thus a nonunit `|Q|` forces infinite projective dimension, as seen by
testing against the trivial representation on `A` itself.

For example, the quotient of the units of a local field by the principal units is cyclic
of order `q - 1`. Over a field of characteristic dividing `q - 1`, this obstructs a bounded
projective resolution of compact induction of the trivial representation.
-/

public section

open CategoryTheory CategoryTheory.Abelian Representation

universe w u

namespace TauCeti.SmoothRep

variable {A : Type u} [CommRing A] {G : Type u} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {U : OpenSubgroup G} {Q : Type u} [Group Q]
  [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q] [IsCyclic Q]
  {φ : (U : Subgroup G) →ₜ* Q} (hφ : IsOpenQuotientMap φ)
  [CompactSpace (φ : (U : Subgroup G) →* Q).ker]
  (hN : HasUnitProOrder A (φ : (U : Subgroup G) →* Q).ker)

include hφ hN

/-- Positive even Ext to trivial coefficients detects divisibility by the quotient order. -/
theorem subsingleton_ext_coset_trivial_even_iff [HasExt.{w} (SmoothRep.{u} A G)]
    (M : Type u) [AddCommGroup M] [Module A M] (n : ℕ) [NeZero n] (hn : Even n) :
    Subsingleton (Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G))))
      (of (trivial A G M)) n) ↔ Function.Surjective (fun m : M => (Nat.card Q : A) • m) := by
  let e := (groupCohomology.functor A Q n).mapIso (levelInvariantsTrivialIso A φ hφ M)
  exact ((extCosetEquiv hφ hN (of (trivial A G M)) n).trans
    e.symm.toLinearEquiv).toEquiv.subsingleton_congr.trans
      (Rep.FiniteCyclicGroup.subsingleton_groupCohomology_trivial_even_iff_surjective_smul
        A M n hn)

/-- If the finite cyclic quotient has nonunit order, the coset representation has infinite
projective dimension in the category of smooth representations. -/
theorem projectiveDimension_coset_eq_top (hQ : ¬ IsUnit (Nat.card Q : A)) :
    projectiveDimension (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) = ⊤ := by
  let := HasExt.standard (SmoothRep.{u} A G)
  by_contra h
  obtain ⟨n, hn⟩ := (projectiveDimension_ne_top_iff _).mp h
  have he := HasProjectiveDimensionLT.subsingleton
    (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) (n + 1) (2 * (n + 1)) (by omega)
    (of (trivial A G A))
  obtain ⟨x, hx⟩ := (subsingleton_ext_coset_trivial_even_iff hφ hN A _ (even_two_mul _)).mp he 1
  exact hQ (isUnit_iff_exists_inv.mpr ⟨x, hx⟩)

end TauCeti.SmoothRep
