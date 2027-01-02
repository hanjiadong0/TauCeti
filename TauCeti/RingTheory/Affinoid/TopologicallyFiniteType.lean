/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Affinoid.SupSeminorm
public import TauCeti.RingTheory.Huber.TopologicallyFiniteType.ResidueField

import TauCeti.Analysis.Normed.Group.Quotient
import TauCeti.RingTheory.Affinoid.Continuity
import TauCeti.RingTheory.Affinoid.PowerBounded
import TauCeti.RingTheory.Huber.Restricted.Noetherian
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Complete
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.UnitBall
import TauCeti.Topology.Algebra.Ring.Ideal

/-!
# Affinoid algebras are the algebras topologically of finite type

Let `K` be a complete nonarchimedean field with a nontrivial absolute value. There are two
notions of an affinoid `K`-algebra in the library.

* The classical one, `TauCeti.IsAffinoidAlgebra K B`, is purely algebraic: `B` is a quotient of a
  Tate algebra `K⟨X₁, …, Xₙ⟩` as a `K`-algebra, with no norm or topology on `B`.
* Huber's one is topological: `B` is a topological `K`-algebra admitting an open quotient map of
  `K`-algebras from the completed Tate algebra, that is
  `TauCeti.Huber.IsTopologicallyFiniteType (algebraMap K B)` (Wedhorn, Definition 5.57). Together
  with its power-bounded subring `B°`, such an algebra is what Wedhorn's Definition 7.56 calls an
  affinoid `K`-algebra.

This file proves that the two notions agree on every complete ultrametric normed `K`-algebra `B`
(`TauCeti.Huber.isTopologicallyFiniteType_algebraMap_iff_isAffinoidAlgebra`). One direction holds
for any topology on `B` (`TauCeti.Huber.IsTopologicallyFiniteType.exists_surjective_algHom`). For
the other, every surjection `π : K⟨X₁, …, Xₙ⟩ → B` of `K`-algebras is automatically continuous
(`TauCeti.IsAffinoidAlgebra.continuous_algHom`). Read through the identification of the completed
Huber Tate algebra with the Gauss-normed one
(`TauCeti.Huber.restrictedMvPowerSeriesCompletionGaussAlgEquiv`), it is then a presentation in
Huber's sense by the open mapping theorem
(`TauCeti.Huber.isStrictlyTopologicallyFiniteType_of_surjective`). Thus every algebraic Tate
presentation of `B` induces its norm topology.

So the theory of algebras topologically of finite type applies to the classical affinoid algebras
with their Banach topology. In particular they are strongly noetherian Tate rings
(`TauCeti.IsAffinoidAlgebra.isStronglyNoetherian`), and their adic spectra are affinoid adic
spaces (`TauCeti.ValuationSpectrum.isAdic_presentationLimitPreAdicSpace_of_isAffinoidAlgebra`).

Conversely, a topological `K`-algebra topologically of finite type is a quotient of a Gauss-normed
Tate algebra by a closed ideal, with the topology of the residue norm
(`TauCeti.Huber.IsTopologicallyFiniteType.exists_continuousAlgEquiv_quotient`). So the description
of the power-bounded elements by the supremum seminorm holds for it without a choice of norm.

## Main results

* `TauCeti.IsAffinoidAlgebra.isTopologicallyFiniteType`: a complete ultrametric normed affinoid
  `K`-algebra is topologically of finite type over `K`.
* `TauCeti.Huber.isTopologicallyFiniteType_algebraMap_iff_isAffinoidAlgebra`: for a complete
  ultrametric normed `K`-algebra, being topologically of finite type over `K` is equivalent to
  being affinoid.
* `TauCeti.IsAffinoidAlgebra.isStronglyNoetherian`: a complete ultrametric normed affinoid
  `K`-algebra is strongly noetherian.
* `TauCeti.Huber.IsTopologicallyFiniteType.isPowerBounded_iff_supSeminorm_le_one`: in a
  `K`-algebra topologically of finite type, `f` is power-bounded if and only if `|f|sup ≤ 1`.
* `TauCeti.Huber.IsTopologicallyFiniteType.isPowerBounded_iff_isIntegral_map_unitClosedBall`: for
  a surjection `π : K⟨X₁, …, Xₙ⟩ → A` of `K`-algebras onto an algebra topologically of finite type,
  `f` is power-bounded if and only if it is integral over the image of the Gauss unit ball.
* `TauCeti.Huber.powerBoundedSubring_eq_integralClosure_map`: for an open quotient map
  `π : K⟨X₁, …, Xₙ⟩ → A` of topological rings, `A°` is the integral closure of `π(K⟨X₁, …, Xₙ⟩°)`.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Definition 5.57 and
  Definition 7.56.
* [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §6.1.1 and
  §6.1.3, and §6.3.4 for the integrality of power-bounded elements.
-/

public section

namespace TauCeti

open Huber

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]

namespace IsAffinoidAlgebra

/-- **A complete ultrametric normed affinoid algebra is topologically of finite type** (Wedhorn,
Definition 5.57): its norm topology is the quotient topology of a Tate presentation. Every
surjection `K⟨X₁, …, Xₙ⟩ → B` of `K`-algebras is a presentation in Huber's sense, by automatic
continuity and the open mapping theorem. -/
theorem isTopologicallyFiniteType (hB : IsAffinoidAlgebra K B) :
    IsTopologicallyFiniteType (algebraMap K B) := by
  obtain ⟨n, π, hπ⟩ := (isAffinoidAlgebra_iff K B).mp hB
  have := MvPowerSeries.isNoetherianRing_isRestricted_subring (K := K) (c := fun _ : Fin n ↦ 1)
  -- precompose with the identification of the completed Tate algebra with the Gauss-normed one
  let e := restrictedMvPowerSeriesCompletionGaussAlgEquiv (n := n) (R := K)
  have hc : Continuous (π.comp e.toAlgHom) := by
    simpa [e] using
      (hB.continuous_algHom π).comp continuous_restrictedMvPowerSeriesCompletionGaussEquiv
  exact (isStrictlyTopologicallyFiniteType_of_surjective (π.comp e.toAlgHom) hc.continuousAt
    (hπ.comp e.surjective)).isTopologicallyFiniteType

/-- **A complete ultrametric normed affinoid algebra is strongly noetherian**: being topologically
of finite type over the strongly noetherian Tate ring `K`, every completed Tate algebra over it is
noetherian. -/
theorem isStronglyNoetherian (hB : IsAffinoidAlgebra K B) : IsStronglyNoetherian B :=
  have : IsTateRing B := IsTateRing.of_normedAlgebra K B
  hB.isTopologicallyFiniteType.isStronglyNoetherian

end IsAffinoidAlgebra

/-- **Affinoid algebras are the algebras topologically of finite type.** A complete ultrametric
normed `K`-algebra `B` is topologically of finite type over `K` in Huber's sense (Wedhorn,
Definition 5.57) exactly when it is a quotient of a Tate algebra `K⟨X₁, …, Xₙ⟩` as a
`K`-algebra. -/
theorem Huber.isTopologicallyFiniteType_algebraMap_iff_isAffinoidAlgebra :
    IsTopologicallyFiniteType (algebraMap K B) ↔ IsAffinoidAlgebra K B :=
  ⟨fun h ↦ (isAffinoidAlgebra_iff K B).mpr h.exists_surjective_algHom,
    IsAffinoidAlgebra.isTopologicallyFiniteType⟩

namespace Huber.IsTopologicallyFiniteType

variable {A : Type*} [CommRing A] [TopologicalSpace A] [Algebra K A]

local notation "Tate " σ:max => MvPowerSeries.IsRestricted.subring (R := K) (fun _ : σ ↦ 1)

/-- **An algebra topologically of finite type is a quotient of a Tate algebra by a closed ideal**,
as a topological `K`-algebra. The quotient carries the topology of its residue norm. -/
theorem exists_continuousAlgEquiv_quotient (hA : IsTopologicallyFiniteType (algebraMap K A)) :
    ∃ (n : ℕ) (I : Ideal (Tate (Fin n))),
      IsClosed (I : Set (Tate (Fin n))) ∧ Nonempty ((Tate (Fin n) ⧸ I) ≃A[K] A) := by
  obtain ⟨n, π, hπ, hcomp⟩ :=
    isStrictlyTopologicallyFiniteType_iff.mp hA.isStrictlyTopologicallyFiniteType
  -- the presentation, read on the Gauss-normed Tate algebra
  let ε := (restrictedMvPowerSeriesCompletionGaussAlgEquiv (n := n) (R := K)).symm
  have hε : Continuous ε := by
    simpa [ε] using continuous_restrictedMvPowerSeriesCompletionGaussEquiv_symm (n := n) (R := K)
  have hε' : Continuous ε.symm := by
    simpa [ε] using continuous_restrictedMvPowerSeriesCompletionGaussEquiv (n := n) (R := K)
  let φ : Tate (Fin n) →ₐ[K] A :=
    { π with commutes' := RingHom.congr_fun hcomp : restrictedMvPowerSeriesCompletion n K →ₐ[K] A
      }.comp ε.toAlgHom
  have hφ : IsOpenQuotientMap φ :=
    hπ.comp (Homeomorph.mk ε.toEquiv hε hε').isOpenQuotientMap
  have he : IsHomeomorph (Ideal.kerLiftAlg φ) :=
    RingHom.isHomeomorph_kerLift (f := (φ : Tate (Fin n) →+* A)) hφ.isQuotientMap
  refine ⟨n, RingHom.ker (φ : Tate (Fin n) →+* A), ?_,
    ⟨{ toAlgEquiv := AlgEquiv.ofBijective (Ideal.kerLiftAlg φ) he.bijective
       continuous_toFun := he.continuous
       continuous_invFun := (Equiv.continuous_symm_iff
         (AlgEquiv.ofBijective (Ideal.kerLiftAlg φ) he.bijective).toEquiv).mpr he.isOpenMap }⟩⟩
  simpa [RingHom.ker_eq] using (hA.isClosed_ideal ⊥).preimage hφ.continuous

/-- The case of `TauCeti.Huber.IsTopologicallyFiniteType.isPowerBounded_iff_supSeminorm_le_one` for
a quotient of a normed affinoid algebra by a closed ideal, where the residue norm is available. -/
private theorem isPowerBounded_iff_supSeminorm_le_one_of_quotient {B : Type*} [NormedCommRing B]
    [IsUltrametricDist B] [NormedAlgebra K B] [CompleteSpace B] (hB : IsAffinoidAlgebra K B)
    (I : Ideal B) [IsClosed (I : Set B)] (e : (B ⧸ I) ≃A[K] A) {f : A} :
    IsPowerBounded f ↔ supSeminorm K f ≤ 1 := by
  have hQ := hB.quotient I
  have hA := hQ.of_surjective e.toAlgEquiv.toAlgHom e.surjective
  have hsup : supSeminorm K (e.symm f) = supSeminorm K f :=
    le_antisymm (hA.supSeminorm_map_le hQ e.symm.toAlgEquiv.toAlgHom f) <| by
      simpa using hQ.supSeminorm_map_le hA e.toAlgEquiv.toAlgHom (e.symm f)
  rw [← hsup, ← e.symm.isPowerBounded_apply_iff]
  exact hQ.isPowerBounded_iff_supSeminorm_le_one

/-- **Power-bounded elements.** In a `K`-algebra topologically of finite type an element is
power-bounded if and only if its supremum seminorm is at most one. -/
theorem isPowerBounded_iff_supSeminorm_le_one (hA : IsTopologicallyFiniteType (algebraMap K A))
    {f : A} : IsPowerBounded f ↔ supSeminorm K f ≤ 1 := by
  obtain ⟨n, I, hI, ⟨e⟩⟩ := hA.exists_continuousAlgEquiv_quotient
  exact isPowerBounded_iff_supSeminorm_le_one_of_quotient isAffinoidAlgebra_tate I e

/-- **Power-bounded elements are the integral elements over a presentation ring.** Let `A` be a
`K`-algebra topologically of finite type and `π : K⟨X⟩ → A` a surjection of `K`-algebras. An
element of `A` is power-bounded if and only if it is integral over the image under `π` of the Gauss
unit ball. Nilpotents are allowed in `A`. -/
theorem isPowerBounded_iff_isIntegral_map_unitClosedBall
    (hA : IsTopologicallyFiniteType (algebraMap K A)) {σ : Type*} [Finite σ]
    (π : Tate σ →ₐ[K] A) (hπ : Function.Surjective π) {f : A} :
    IsPowerBounded f ↔ IsIntegral ((Subring.unitClosedBall (Tate σ)).map π.toRingHom) f := by
  rw [hA.isPowerBounded_iff_supSeminorm_le_one,
    π.isIntegral_map_unitClosedBall_iff_supSeminorm_le_one hπ]

end Huber.IsTopologicallyFiniteType

/-- **The power-bounded subring is the integral closure of a presentation ring.** For an open
quotient map `π : K⟨X₁, …, Xₙ⟩ → A` of topological rings, the power-bounded subring of `A` is the
integral closure of the image of the power-bounded subring of `K⟨X₁, …, Xₙ⟩`. Nilpotents are allowed
in `A`. -/
theorem Huber.powerBoundedSubring_eq_integralClosure_map {A : Type*} [CommRing A]
    [TopologicalSpace A] [NonarchimedeanRing A] {n : ℕ}
    {π : restrictedMvPowerSeriesCompletion n K →+* A} (hπ : IsOpenQuotientMap π) :
    powerBoundedSubring A = (integralClosure
      ((powerBoundedSubring (restrictedMvPowerSeriesCompletion n K)).map π) A).toSubring := by
  -- the presentation makes `A` a `K`-algebra topologically of finite type
  let _ : Algebra K A := (π.comp (algebraMap K _)).toAlgebra
  have hA : IsTopologicallyFiniteType (algebraMap K A) :=
    (isStrictlyTopologicallyFiniteType_iff.mpr ⟨n, π, hπ, rfl⟩).isTopologicallyFiniteType
  let e := restrictedMvPowerSeriesCompletionGaussAlgEquiv (n := n) (R := K)
  have he : Continuous e.toRingEquiv := by
    simpa [e] using continuous_restrictedMvPowerSeriesCompletionGaussEquiv (n := n) (R := K)
  have he' : Continuous e.toRingEquiv.symm := by
    simpa [e] using continuous_restrictedMvPowerSeriesCompletionGaussEquiv_symm (n := n) (R := K)
  let φ : MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1) →ₐ[K] A :=
    { π with commutes' := fun _ ↦ rfl : restrictedMvPowerSeriesCompletion n K →ₐ[K] A }.comp
      e.symm.toAlgHom
  -- `φ` maps the Gauss unit ball onto the image under `π` of the power-bounded subring
  have hball := (map_powerBoundedSubring e.toRingEquiv he he').trans
    MvPowerSeries.powerBoundedSubring_eq_unitClosedBall
  have hcomp : φ.toRingHom.comp (e.toRingEquiv : _ →+* _) = π :=
    RingHom.ext fun x ↦ congrArg π (e.symm_apply_apply x)
  have hφ : (Subring.unitClosedBall _).map φ.toRingHom =
      (powerBoundedSubring (restrictedMvPowerSeriesCompletion n K)).map π := by
    rw [← hball, Subring.map_map, hcomp]
  ext a
  rw [mem_powerBoundedSubring, hA.isPowerBounded_iff_isIntegral_map_unitClosedBall φ
    (hπ.surjective.comp e.symm.surjective), hφ]
  rfl

end TauCeti
