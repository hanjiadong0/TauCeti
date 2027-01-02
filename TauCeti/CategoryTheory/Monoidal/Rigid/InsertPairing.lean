/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Insertion and contraction of a pair of factors

In a monoidal category, a morphism `c : 𝟙 ⟶ X ⊗ Y` inserts two factors on the left of an object `Z`,
and a morphism `d : Y ⊗ Z ⟶ 𝟙` contracts the last two factors of `X ⊗ Y ⊗ Z`. For the coevaluation
and the evaluation of an exact pairing, the composite of the two is the identity by a triangle
identity. Here `c` and `d` are arbitrary, so the image of an insertion or a contraction under a
monoidal functor is again one, without a choice of an exact pairing in the target.

## Main definitions

* `CategoryTheory.insertPairing`: the insertion of `c`, a morphism `Z ⟶ X ⊗ Y ⊗ Z`.
* `CategoryTheory.contractPairing`: the contraction along `d`, a morphism `X ⊗ Y ⊗ Z ⟶ X`.

## Main results

* `CategoryTheory.insertPairing_naturality`, `CategoryTheory.contractPairing_naturality`: both are
  natural in the factor that stays.
* `CategoryTheory.insertPairing_coevaluation`: for an exact pairing, the insertion of the
  coevaluation is the unit of `CategoryTheory.tensorLeftAdjunction`.
* `CategoryTheory.insertPairing_coevaluation_comp_contractPairing_evaluation`: the triangle identity
  of an exact pairing.
* `CategoryTheory.map_insertPairing`, `CategoryTheory.map_contractPairing`: the images under a
  monoidal functor.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Section 2.10
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

namespace CategoryTheory

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]

/-- The insertion of a morphism `c : 𝟙 ⟶ X ⊗ Y` on the left of an object `Z`. -/
def insertPairing {X Y : C} (c : 𝟙_ C ⟶ X ⊗ Y) (Z : C) : Z ⟶ X ⊗ Y ⊗ Z :=
  (λ_ Z).inv ≫ c ▷ Z ≫ (α_ X Y Z).hom

/-- The contraction of the last two factors along a morphism `d : Y ⊗ Z ⟶ 𝟙`. -/
def contractPairing (X : C) {Y Z : C} (d : Y ⊗ Z ⟶ 𝟙_ C) : X ⊗ Y ⊗ Z ⟶ X :=
  X ◁ d ≫ (ρ_ X).hom

/-- The defining formula of `insertPairing`. -/
theorem insertPairing_def {X Y : C} (c : 𝟙_ C ⟶ X ⊗ Y) (Z : C) :
    insertPairing c Z = (λ_ Z).inv ≫ c ▷ Z ≫ (α_ X Y Z).hom :=
  (rfl)

/-- The defining formula of `contractPairing`. -/
theorem contractPairing_def (X : C) {Y Z : C} (d : Y ⊗ Z ⟶ 𝟙_ C) :
    contractPairing X d = X ◁ d ≫ (ρ_ X).hom :=
  (rfl)

/-- The insertion of `c` is natural in the object `Z`. -/
@[reassoc]
theorem insertPairing_naturality {X Y Z Z' : C} (c : 𝟙_ C ⟶ X ⊗ Y) (f : Z ⟶ Z') :
    insertPairing c Z ≫ X ◁ Y ◁ f = f ≫ insertPairing c Z' := by
  simp only [insertPairing, Category.assoc, ← associator_naturality_right, whisker_exchange_assoc,
    leftUnitor_inv_naturality_assoc]

/-- The contraction along `d` is natural in the object `X`. -/
@[reassoc]
theorem contractPairing_naturality {X X' Y Z : C} (f : X ⟶ X') (d : Y ⊗ Z ⟶ 𝟙_ C) :
    f ▷ (Y ⊗ Z) ≫ contractPairing X' d = contractPairing X d ≫ f := by
  simp only [contractPairing, Category.assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

section ExactPairing

variable (X Y : C) [ExactPairing X Y]

/-- For an exact pairing, the insertion of the coevaluation is the unit of the adjunction
`tensorLeft Y ⊣ tensorLeft X`. -/
theorem insertPairing_coevaluation (Z : C) :
    insertPairing (η_ X Y) Z = (tensorLeftAdjunction X Y).unit.app Z :=
  (TauCeti.tensorLeftAdjunction_unit_app X Y Z).symm

/-- **The triangle identity.** For an exact pairing, the insertion of the coevaluation followed by
the contraction along the evaluation is the identity. -/
@[reassoc (attr := simp)]
theorem insertPairing_coevaluation_comp_contractPairing_evaluation :
    insertPairing (η_ X Y) X ≫ contractPairing X (ε_ X Y) = 𝟙 X := by
  simp [insertPairing, contractPairing]

end ExactPairing

variable (F : C ⥤ D) [F.Monoidal]

/-- A monoidal functor sends the insertion of `c` to the insertion of the image of `c`, after the
comparison of the tensor products. -/
@[reassoc]
theorem map_insertPairing {X Y : C} (c : 𝟙_ C ⟶ X ⊗ Y) (Z : C) :
    F.map (insertPairing c Z) ≫ δ F X (Y ⊗ Z) ≫ F.obj X ◁ δ F Y Z =
      insertPairing (ε F ≫ F.map c ≫ δ F X Y) (F.obj Z) := by
  simp only [insertPairing, Functor.map_comp, map_leftUnitor_inv, map_whiskerRight, map_associator,
    comp_whiskerRight, Category.assoc, μ_δ_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp, μ_δ, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

/-- A monoidal functor sends the contraction along `d` to the contraction along the image of `d`,
after the comparison of the tensor products. -/
@[reassoc]
theorem map_contractPairing (X : C) {Y Z : C} (d : Y ⊗ Z ⟶ 𝟙_ C) :
    F.obj X ◁ μ F Y Z ≫ μ F X (Y ⊗ Z) ≫ F.map (contractPairing X d) =
      contractPairing (F.obj X) (μ F Y Z ≫ F.map d ≫ η F) := by
  simp only [contractPairing, Functor.map_comp, map_rightUnitor, map_whiskerLeft,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_δ_assoc]

end CategoryTheory
