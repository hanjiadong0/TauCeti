/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Prod

import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Right exactness for a two-piece Čech sequence

Let `B₁` and `B₂` be algebras over a commutative ring `R`, and let `r₁ : B₁ → C` and `r₂ : B₂ → C`
be `R`-linear maps. If `R → B₁ × B₂ → C → 0` is exact, where the second map is
`(u, v) ↦ r₂ v - r₁ u`, then so is

```text
M → (B₁ ⊗ M) × (B₂ ⊗ M) → C ⊗ M → 0
```

for every `R`-module `M`. This is `rTensor_exact` transported along `TensorProduct.lid` and
`TensorProduct.prodLeft`. The first map is `TauCeti.patchingDiagonal`. The sequence applies to the
sections of a module on a cover with two pieces.

## Main results

* `TauCeti.exact_patchingDiagonal_sub_rTensor_iff`: for a map `d (u, v) = r₂ v - r₁ u`, the sequence
  of `M` is exact at `(B₁ ⊗ M) × (B₂ ⊗ M)` if and only if `R → B₁ × B₂ → C` tensored with `M` is
  exact.
* `TauCeti.exact_patchingDiagonal_sub_rTensor`: exactness at `(B₁ ⊗ M) × (B₂ ⊗ M)`, if
  `R → B₁ × B₂ → C → 0` is exact.
* `TensorProduct.sub_rTensor_surjective`: surjectivity of the second map, if `B₁ × B₂ → C` is
  surjective.

## References

* [N. Bourbaki, *Algebra, Chapter 2*], §3.6, for the right exactness of the tensor product.
-/

public section

open LinearMap TensorProduct

/-- If `(u, v) ↦ r₂ v - r₁ u` is a surjective map `B₁ × B₂ → C`, then the difference of `r₂` and
`r₁` tensored with `M` is a surjective map `(B₁ ⊗ M) × (B₂ ⊗ M) → C ⊗ M`. -/
theorem TensorProduct.sub_rTensor_surjective {R B₁ B₂ C : Type*} [CommSemiring R]
    [AddCommMonoid B₁] [Module R B₁] [AddCommMonoid B₂] [Module R B₂] [AddCommGroup C] [Module R C]
    {r₁ : B₁ →ₗ[R] C} {r₂ : B₂ →ₗ[R] C} {d : B₁ × B₂ →ₗ[R] C} (M : Type*) [AddCommMonoid M]
    [Module R M] (hd : ∀ u v, d (u, v) = r₂ v - r₁ u) (hs : Function.Surjective d) :
    Function.Surjective (r₂.rTensor M ∘ₗ snd R (B₁ ⊗[R] M) (B₂ ⊗[R] M) -
      r₁.rTensor M ∘ₗ fst R (B₁ ⊗[R] M) (B₂ ⊗[R] M)) := by
  apply Function.Surjective.of_comp (g := prodLeft R R B₁ B₂ M)
  rw [← LinearEquiv.coe_toLinearMap, ← LinearMap.coe_comp, sub_rTensor_comp_prodLeft M hd]
  exact rTensor_surjective M hs

namespace TauCeti

/-- If `d (u, v) = r₂ v - r₁ u`, then `M → (B₁ ⊗ M) × (B₂ ⊗ M) → C ⊗ M` is exact if and only if
`R → B₁ × B₂ → C`, with the structure map and `d`, is exact after tensoring with `M`. -/
theorem exact_patchingDiagonal_sub_rTensor_iff {R B₁ B₂ C : Type*} [CommSemiring R] [Semiring B₁]
    [Algebra R B₁] [Semiring B₂] [Algebra R B₂] [AddCommGroup C] [Module R C] {r₁ : B₁ →ₗ[R] C}
    {r₂ : B₂ →ₗ[R] C} {d : B₁ × B₂ →ₗ[R] C} (M : Type*) [AddCommMonoid M] [Module R M]
    (hd : ∀ u v, d (u, v) = r₂ v - r₁ u) :
    Function.Exact (patchingDiagonal R B₁ B₂ M)
        (r₂.rTensor M ∘ₗ snd R (B₁ ⊗[R] M) (B₂ ⊗[R] M) -
          r₁.rTensor M ∘ₗ fst R (B₁ ⊗[R] M) (B₂ ⊗[R] M)) ↔
      Function.Exact ((Algebra.linearMap R (B₁ × B₂)).rTensor M) (d.rTensor M) :=
  Function.Exact.iff_of_ladder_linearEquiv (e₃ := LinearEquiv.refl R (C ⊗[R] M))
    (patchingDiagonal_comp_lid R B₁ B₂ M) (by simpa using sub_rTensor_comp_prodLeft M hd)

/-- If `R → B₁ × B₂ → C → 0` is exact, where `R → B₁ × B₂` is the structure map and the second map
is `(u, v) ↦ r₂ v - r₁ u`, then `M → (B₁ ⊗ M) × (B₂ ⊗ M) → C ⊗ M` is exact for every module `M`. -/
theorem exact_patchingDiagonal_sub_rTensor {R B₁ B₂ C : Type*} [CommRing R] [Ring B₁]
    [Algebra R B₁] [Ring B₂] [Algebra R B₂] [AddCommGroup C] [Module R C] {r₁ : B₁ →ₗ[R] C}
    {r₂ : B₂ →ₗ[R] C} {d : B₁ × B₂ →ₗ[R] C} (M : Type*) [AddCommGroup M] [Module R M]
    (hd : ∀ u v, d (u, v) = r₂ v - r₁ u) (h : Function.Exact (algebraMap R (B₁ × B₂)) d)
    (hs : Function.Surjective d) :
    Function.Exact (patchingDiagonal R B₁ B₂ M)
      (r₂.rTensor M ∘ₗ snd R (B₁ ⊗[R] M) (B₂ ⊗[R] M) -
        r₁.rTensor M ∘ₗ fst R (B₁ ⊗[R] M) (B₂ ⊗[R] M)) :=
  (exact_patchingDiagonal_sub_rTensor_iff M hd).mpr
    (rTensor_exact M (f := Algebra.linearMap R (B₁ × B₂)) h hs)

end TauCeti
