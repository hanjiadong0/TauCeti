/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Pair.Basic

import TauCeti.RingTheory.Affinoid.TopologicallyFiniteType
import TauCeti.RingTheory.Huber.Restricted.Gauss.Polydisc

/-!
# The plus ring of an affinoid algebra is its power-bounded subring

Let `K` be a complete nonarchimedean field with a nontrivial absolute value, and let `A` be a
topological ring topologically of finite type over `K`. For a morphism `(K, K°) → (A, A⁺)` of
Huber pairs to be topologically of finite type, the plus ring `A⁺` has to be the integral closure of
the image of `K°⟨X₁, …, Xₙ⟩` under a presentation of `A`. This integral closure is `A°` for every
presentation, so `A°` is the only plus ring for which the morphism is topologically of finite type.

## Main results

* `TauCeti.Huber.Pair.Hom.isTopologicallyFiniteType_iff_toRingHom_and_eq_powerBounded`: a morphism
  `(K, K°) → (A, A⁺)` is topologically of finite type if and only if `K → A` is and `A⁺ = A°`.
* `TauCeti.Huber.Pair.eq_powerBounded_iff_of_isTopologicallyFiniteType`: for an open quotient `A` of
  some `K⟨X₁, …, Xₙ⟩`, a plus ring `A⁺` is the integral closure of the image of `K⟨X₁, …, Xₘ⟩°`
  under some open quotient map `K⟨X₁, …, Xₘ⟩ → A` if and only if `A⁺ = A°`.

## References

* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217
  (1994), 513–551, Lemma 4.4.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Definition 7.56 and
  Definition 8.42.
-/

public section

namespace TauCeti.Huber.Pair

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A] {U : Pair A}

/-- **The plus ring of an affinoid algebra is its power-bounded subring** (Huber, Lemma 4.4). Over
a complete nonarchimedean field `K`, a morphism `(K, K°) → (A, A⁺)` of Huber pairs is topologically
of finite type if and only if the ring homomorphism `K → A` is topologically of finite type and
`A⁺ = A°`. -/
theorem Hom.isTopologicallyFiniteType_iff_toRingHom_and_eq_powerBounded
    {f : Hom (powerBounded K) U} :
    f.IsTopologicallyFiniteType ↔
      Huber.IsTopologicallyFiniteType f.toRingHom ∧ U = powerBounded A := by
  refine ⟨fun hf ↦ ⟨hf.isTopologicallyFiniteType_toRingHom, Pair.ext ?_⟩, fun ⟨hf, hU⟩ ↦ ?_⟩
  · obtain ⟨n, π, hπ, -⟩ := hf.exists_isQuotientMapping_one_weight
    rw [powerBounded_plus, powerBoundedSubring_eq_integralClosure_map hπ.isOpenQuotientMap,
      ← polydiscPlus_powerBounded]
    exact hπ.plus_eq
  · obtain ⟨n, π, hπ, hcomm⟩ :=
      isStrictlyTopologicallyFiniteType_iff.mp hf.isStrictlyTopologicallyFiniteType
    refine isTopologicallyFiniteType_iff_exists_isOpenQuotientMap.mpr
      ⟨n, _, fun _ ↦ Set.finite_singleton 1, isWeightFamily_one_weight, π, hπ, hcomm, ?_⟩
    rw [hU, powerBounded_plus, powerBoundedSubring_eq_integralClosure_map hπ,
      ← polydiscPlus_powerBounded]

/-- Let `A` be an open quotient of some `K⟨X₁, …, Xₙ⟩`. A plus ring `A⁺` of `A` is the integral
closure of the image of `K⟨X₁, …, Xₘ⟩°` under some open quotient map `K⟨X₁, …, Xₘ⟩ → A` if and only
if `A⁺ = A°`. The open quotient map is not required to be the given one. -/
theorem eq_powerBounded_iff_of_isTopologicallyFiniteType {n : ℕ}
    {π : restrictedMvPowerSeriesCompletion n K →+* A} (hπ : IsOpenQuotientMap π) :
    (∃ (m : ℕ) (ψ : restrictedMvPowerSeriesCompletion m K →+* A), IsOpenQuotientMap ψ ∧
        U.plus = (integralClosure ((powerBoundedSubring
          (restrictedMvPowerSeriesCompletion m K)).map ψ) A).toSubring) ↔
      U = powerBounded A := by
  refine ⟨fun ⟨m, ψ, hψ, hU⟩ ↦ Pair.ext ?_, fun hU ↦ ⟨n, π, hπ, ?_⟩⟩
  · rw [hU, powerBounded_plus, powerBoundedSubring_eq_integralClosure_map hψ]
  · rw [hU, powerBounded_plus, powerBoundedSubring_eq_integralClosure_map hπ]

end TauCeti.Huber.Pair
