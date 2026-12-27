/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.TensorAction

/-!
# Monoidal functors that commute with tensor actions

Let a monoidal category `S` act on monoidal categories `C` and `D` by monoidal functors, and let
`F : C ⥤ D` be a monoidal functor with lineators `s ⊙ₗ F X ⟶ F (s ⊙ₗ X)`. The functor `F` commutes
with the actions as a monoidal functor if the lineator of each `s : S` is a monoidal
transformation. Then the lineators are compatible with the tensor comparisons
`s ⊙ₗ (X ⊗ Y) ≅ (s ⊙ₗ X) ⊗ (s ⊙ₗ Y)` and the unit comparisons `s ⊙ₗ 𝟙_ ≅ 𝟙_` of the two actions.

## Main definitions

* `CategoryTheory.Functor.LaxLeftLinear.lineator`: the lineators of `F` at a fixed `s : S` as a
  natural transformation.
* `TauCeti.TensorAction.IsTensorLinear`: the lineators of `F` are monoidal transformations.

## Main results

* `TauCeti.TensorAction.IsTensorLinear.actionHomRight_μ_comp_μₗ` and `actionHomRight_ε_comp_μₗ`:
  the compatibility of the lineators with the tensor and the unit comparisons.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205 (2015), Definition 2.7.1 and §4.15.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor

/-- The lineators `s ⊙ₗ F X ⟶ F (s ⊙ₗ X)` of a lax linear functor at a fixed `s : S`, as a natural
transformation. The body is exposed, because the components are the lineators by definition. -/
@[expose, simps]
def CategoryTheory.Functor.LaxLeftLinear.lineator {S C D : Type*} [Category* S]
    [MonoidalCategory S] [Category* C] [Category* D] [MonoidalLeftAction S C]
    [MonoidalLeftAction S D] (F : C ⥤ D) [F.LaxLeftLinear S] (s : S) :
    F ⋙ actionLeft D s ⟶ actionLeft C s ⋙ F where
  app X := LaxLeftLinear.μₗ F s X
  naturality _ _ f := LaxLeftLinear.μₗ_naturality_right F s f

namespace TauCeti.TensorAction

variable {S C D : Type*} [Category* S] [MonoidalCategory S] [Category* C] [MonoidalCategory C]
  [Category* D] [MonoidalCategory D] [MonoidalLeftAction S C] [MonoidalLeftAction S D]
  [TensorAction S C] [TensorAction S D]

variable (S) in
/-- A lax monoidal functor that is lax linear for actions of `S` by monoidal functors is *tensor
linear* if its lineators are monoidal transformations. For `S = Discrete G` this is a monoidal
functor that commutes with the actions of the group `G`. -/
class IsTensorLinear (F : C ⥤ D) [F.LaxMonoidal] [F.LaxLeftLinear S] : Prop where
  /-- The lineators at each `s : S` are a monoidal transformation. -/
  isMonoidal_lineator (F) (s : S) : NatTrans.IsMonoidal (LaxLeftLinear.lineator F s)

attribute [instance] IsTensorLinear.isMonoidal_lineator

namespace IsTensorLinear

variable (F : C ⥤ D) [F.LaxMonoidal] [F.LaxLeftLinear S] [IsTensorLinear S F] (s : S)

/-- The lineators are compatible with the tensor comparisons of the actions. -/
@[reassoc]
theorem actionHomRight_μ_comp_μₗ (X Y : C) :
    s ⊴ₗ LaxMonoidal.μ F X Y ≫ LaxLeftLinear.μₗ F s (X ⊗ Y) ≫
        F.map (actionTensorObjIso s X Y).hom =
      (actionTensorObjIso s (F.obj X) (F.obj Y)).hom ≫
        (LaxLeftLinear.μₗ F s X ⊗ₘ LaxLeftLinear.μₗ F s Y) ≫ LaxMonoidal.μ F (s ⊙ₗ X) (s ⊙ₗ Y) := by
  have h : ((actionTensorObjIso s (F.obj X) (F.obj Y)).inv ≫ s ⊴ₗ LaxMonoidal.μ F X Y) ≫
      LaxLeftLinear.μₗ F s (X ⊗ Y) =
        (LaxLeftLinear.μₗ F s X ⊗ₘ LaxLeftLinear.μₗ F s Y) ≫
          LaxMonoidal.μ F (s ⊙ₗ X) (s ⊙ₗ Y) ≫ F.map (actionTensorObjIso s X Y).inv :=
    NatTrans.IsMonoidal.tensor (τ := LaxLeftLinear.lineator F s) X Y
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, h, Category.assoc, Category.assoc,
    ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id]

/-- The lineators are compatible with the unit comparisons of the actions. -/
@[reassoc]
theorem actionHomRight_ε_comp_μₗ :
    s ⊴ₗ LaxMonoidal.ε F ≫ LaxLeftLinear.μₗ F s (𝟙_ C) ≫ F.map (actionTensorUnitIso C s).hom =
      (actionTensorUnitIso D s).hom ≫ LaxMonoidal.ε F := by
  have h : ((actionTensorUnitIso D s).inv ≫ s ⊴ₗ LaxMonoidal.ε F) ≫
      LaxLeftLinear.μₗ F s (𝟙_ C) = LaxMonoidal.ε F ≫ F.map (actionTensorUnitIso C s).inv :=
    NatTrans.IsMonoidal.unit (τ := LaxLeftLinear.lineator F s)
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, h, Category.assoc,
    ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id]

end IsTensorLinear

/-- The constructor of `IsTensorLinear` from the compatibility of the lineators with the comparisons
of the two actions. -/
theorem IsTensorLinear.of_comp_μₗ (F : C ⥤ D) [F.LaxMonoidal] [F.LaxLeftLinear S]
    (tensor : ∀ (s : S) (X Y : C),
      s ⊴ₗ LaxMonoidal.μ F X Y ≫ LaxLeftLinear.μₗ F s (X ⊗ Y) ≫
          F.map (actionTensorObjIso s X Y).hom =
        (actionTensorObjIso s (F.obj X) (F.obj Y)).hom ≫
          (LaxLeftLinear.μₗ F s X ⊗ₘ LaxLeftLinear.μₗ F s Y) ≫ LaxMonoidal.μ F (s ⊙ₗ X) (s ⊙ₗ Y))
    (unit : ∀ s : S,
      s ⊴ₗ LaxMonoidal.ε F ≫ LaxLeftLinear.μₗ F s (𝟙_ C) ≫ F.map (actionTensorUnitIso C s).hom =
        (actionTensorUnitIso D s).hom ≫ LaxMonoidal.ε F) :
    IsTensorLinear S F where
  isMonoidal_lineator s :=
    { unit := by
        have h : ((actionTensorUnitIso D s).inv ≫ s ⊴ₗ LaxMonoidal.ε F) ≫
            LaxLeftLinear.μₗ F s (𝟙_ C) =
              LaxMonoidal.ε F ≫ F.map (actionTensorUnitIso C s).inv := by
          rw [Category.assoc, Iso.inv_comp_eq, ← cancel_mono (F.map (actionTensorUnitIso C s).hom)]
          simp only [Category.assoc, unit, ← F.map_comp, Iso.inv_hom_id, F.map_id,
            Category.comp_id]
        exact h
      tensor X Y := by
        have h : ((actionTensorObjIso s (F.obj X) (F.obj Y)).inv ≫ s ⊴ₗ LaxMonoidal.μ F X Y) ≫
            LaxLeftLinear.μₗ F s (X ⊗ Y) =
              (LaxLeftLinear.μₗ F s X ⊗ₘ LaxLeftLinear.μₗ F s Y) ≫
                LaxMonoidal.μ F (s ⊙ₗ X) (s ⊙ₗ Y) ≫ F.map (actionTensorObjIso s X Y).inv := by
          rw [Category.assoc, Iso.inv_comp_eq, ← cancel_mono (F.map (actionTensorObjIso s X Y).hom)]
          simp only [Category.assoc, tensor, ← F.map_comp, Iso.inv_hom_id, F.map_id,
            Category.comp_id]
        exact h }

end TauCeti.TensorAction
