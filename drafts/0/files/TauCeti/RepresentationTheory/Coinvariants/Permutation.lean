/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants

/-!
# Coinvariants of a representation permuting a basis

If a group `G` acts on a set `T` and a representation `ρ` of `G` permutes a basis indexed by `T`
in the same way, then the coinvariants of `ρ` are free on the orbits of `G` on `T`.

## Main definitions

* `Representation.Coinvariants.equivFinsuppOrbits`: the coinvariants are linearly equivalent to the
  finitely supported functions on the orbits, under the hypothesis that `ρ` permutes the basis
  compatibly with the action of `G` on `T`.
-/

public section

open MulAction

namespace Representation.Coinvariants

variable {k G T V : Type*} [CommRing k] [Group G] [MulAction G T] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (b : Module.Basis T k V) (hb : ∀ (g : G) (t : T), ρ g (b t) = b (g • t))

/-- The coinvariants of a representation that permutes a basis compatibly with an action on the
index set are linearly equivalent to the finitely supported functions on the orbits. -/
noncomputable def equivFinsuppOrbits : ρ.Coinvariants ≃ₗ[k] (orbitRel.Quotient G T →₀ k) :=
  LinearEquiv.ofLinear
    (lift ρ (b.constr k fun t ↦ Finsupp.single (Quotient.mk (orbitRel G T) t) 1) fun g ↦
      b.ext fun t ↦ by
        have h : Quotient.mk (orbitRel G T) (g • t) = Quotient.mk (orbitRel G T) t :=
          Quotient.sound (mem_orbit t g)
        simp [hb, h])
    (Finsupp.linearCombination k <| Quotient.lift (fun t ↦ mk ρ (b t)) fun s t ⟨g, hg⟩ ↦ by
      rw [← hg]
      simp only
      rw [← hb, mk_self_apply])
    (Finsupp.lhom_ext fun q a ↦ by
      induction q using Quotient.inductionOn with
      | h t => simp)
    (hom_ext <| b.ext fun t ↦ by simp)

/-- The class of a basis vector goes to the indicator function of its orbit. -/
@[simp]
theorem equivFinsuppOrbits_mk_basis (t : T) :
    equivFinsuppOrbits ρ b hb (mk ρ (b t)) =
      Finsupp.single (Quotient.mk (orbitRel G T) t) 1 := by
  simp [equivFinsuppOrbits]

/-- The indicator function of an orbit comes from the class of any of its basis vectors. -/
@[simp]
theorem equivFinsuppOrbits_symm_single (t : T) (a : k) :
    (equivFinsuppOrbits ρ b hb).symm (Finsupp.single (Quotient.mk (orbitRel G T) t) a) =
      a • mk ρ (b t) := by
  simp [equivFinsuppOrbits]

end Representation.Coinvariants
