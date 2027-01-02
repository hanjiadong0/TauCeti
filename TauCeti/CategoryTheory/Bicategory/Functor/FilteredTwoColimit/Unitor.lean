/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Monoidal
public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.TensorUnit

/-!
# The unitors on a filtered 2-colimit

Let a monoidal pseudofunctor on a filtered or empty category take values in monoidal categories
with strong monoidal transition functors. The image of the tensor unit of any stage is a unit
object for the tensor bifunctor `TauCeti.CategoryTheory.FilteredTwoColimit.tensor` on the
2-colimit. This file constructs the left and right unitors for the unit of a given stage, and
proves that they are natural and compatible with the comparisons
`TauCeti.CategoryTheory.FilteredTwoColimit.tensorUnitIso` between the units of two stages.
The triangle identity is not treated here.

## Main definitions

* `TauCeti.CategoryTheory.FilteredTwoColimit.leftUnitor`: the left unitor for the unit of a stage.
* `TauCeti.CategoryTheory.FilteredTwoColimit.rightUnitor`: the right unitor for the unit of a
  stage.

## Main results

* `TauCeti.CategoryTheory.FilteredTwoColimit.tensorToStage_comp_ι_map_leftUnitor_hom` and
  `TauCeti.CategoryTheory.FilteredTwoColimit.tensorToStage_comp_ι_map_rightUnitor_hom`: the
  unitors are computed by the unitors of any stage.
* `TauCeti.CategoryTheory.FilteredTwoColimit.tensor_map_tensorUnitIso_hom_comp_leftUnitor_hom` and
  `TauCeti.CategoryTheory.FilteredTwoColimit.tensor_map_tensorUnitIso_hom_comp_rightUnitor_hom`:
  the unitors for the units of two stages agree, naturally in the object.
-/

public section

universe v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor MonoidalCategory IsFiltered
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable {J : Type u} [Category.{v} J] {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}}
  [∀ X, MonoidalCategory (F.obj X)]
  [∀ {X Y : LocallyDiscrete J} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal] [F.IsMonoidal]
  [IsFilteredOrEmpty J] {i j k : J} {A B : FilteredTwoColimit F}

/-- Removing the unit comparison of a transition functor before comparing units is the same as
identifying the image under the transition functor and comparing the units of the earlier stage. -/
private theorem ι_map_η_comp_tensorUnitIso_hom (a : i ⟶ j) (k : J) :
    (ι F j).map (η (F.map a.toLoc).toFunctor) ≫ (tensorUnitIso F j k).hom =
      (ιCompIso (F := F) a).hom.app (𝟙_ _) ≫ (tensorUnitIso F i k).hom := by
  rw [← tensorUnitIso_hom_comp F j i k, ← ι_map_ε_comp_ιCompIso_hom_app, Category.assoc,
    ← Functor.map_comp_assoc, η_ε, CategoryTheory.Functor.map_id, Category.id_comp]

-- Not tagged `simp`: this is the step from which `tensorToStage_comp_ι_map_leftUnitor_hom`,
-- the simp form in terms of `leftUnitor`, follows.
/-- The left unitors of two stages are compatible with the tensor of a colimit arrow and the
comparison between the images of the two tensor units. -/
@[reassoc]
theorem tensorHom_tensorUnitIso_hom_comp_ι_map_leftUnitor_hom {X : F.obj (.mk i)}
    {Y : F.obj (.mk j)} (f : (ι F i).obj X ⟶ (ι F j).obj Y) :
    tensorHom (tensorUnitIso F i j).hom f ≫ (ι F j).map (λ_ Y).hom =
      (ι F i).map (λ_ X).hom ≫ f := by
  -- `exists_homMk f`, stated with `i`, `j`, `X` and `Y` so that the rewrites below find them.
  obtain ⟨k, a, b, φ, rfl⟩ : ∃ (k : J) (a : i ⟶ k) (b : j ⟶ k)
      (φ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y), homMk a b φ = f :=
    exists_homMk f
  rw [tensorUnitIso_hom_eq_homMk F a b, tensorHom_homMk, ι_map_eq_homMk _ a, ι_map_eq_homMk _ b,
    homMk_comp_homMk, homMk_comp_homMk]
  congr 1
  -- Plan: write the left unitors of `i` and `j` as images of those of the stage `k`, cancel
  -- `μ ≫ δ` and `ε ≫ η`, then move `φ` across the unitor of `k` by naturality.
  rw [map_leftUnitor (F.map b.toLoc).toFunctor Y, map_leftUnitor (F.map a.toLoc).toFunctor X]
  simp only [Category.assoc, μ_δ_assoc]
  rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.assoc, ε_η, Category.comp_id,
    Category.comp_id, ← MonoidalCategory.leftUnitor_naturality φ,
    ← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.comp_id]

/-- The left unitor of the tensor bifunctor on the filtered 2-colimit, for the image of the tensor
unit of the stage `i`. It is given by the left unitor of a common stage of `i` and the object, and
`TauCeti.CategoryTheory.FilteredTwoColimit.tensorToStage_comp_ι_map_leftUnitor_hom` computes it
at any stage. -/
noncomputable def leftUnitor (i : J) (A : FilteredTwoColimit F) :
    (tensor F).obj ((ι F i).obj (𝟙_ (F.obj (.mk i))), A) ≅ A :=
  (ι F (IsFiltered.max i A.stage)).mapIso
    (whiskerRightIso (εIso (F.map (leftToMax i A.stage).toLoc).toFunctor).symm
      ((F.map (rightToMax i A.stage).toLoc).toFunctor.obj A.obj) ≪≫
        λ_ ((F.map (rightToMax i A.stage).toLoc).toFunctor.obj A.obj)) ≪≫
    (ιCompIso (F := F) (rightToMax i A.stage)).app A.obj

/-- The tensor of the comparison of units with an arrow from `A` to the image of an object of any
one stage `k`, followed by the left unitor of the stage `k`, is the left unitor on the 2-colimit
followed by that arrow. -/
@[reassoc (attr := simp)]
theorem tensorToStage_comp_ι_map_leftUnitor_hom (i : J) {X : F.obj (.mk k)}
    (f : A ⟶ (ι F k).obj X) :
    tensorToStage (tensorUnitIso F i k).hom f ≫ (ι F k).map (λ_ X).hom =
      (leftUnitor i A).hom ≫ f := by
  have hd : (leftUnitor i A).hom ≫ f =
      (ι F _).map (η (F.map (leftToMax i A.stage).toLoc).toFunctor ▷ _) ≫
      (ι F _).map (λ_ ((F.map (rightToMax i A.stage).toLoc).toFunctor.obj A.obj)).hom ≫
        (ιCompIso (F := F) (rightToMax i A.stage)).hom.app A.obj ≫ f := by
    rw [← Functor.map_comp_assoc]
    -- `exact` unfolds `(leftUnitor i A).hom` to `(ι F _).map _ ≫ (ιCompIso _).hom.app _`, and
    -- `(εIso _).inv` to `η _`. These equalities hold by definition only, so `rw [Category.assoc]`
    -- does not see the inner composition.
    exact Category.assoc _ _ _
  rw [tensorToStage_def]
  dsimp only [ι_obj_stage, ι_obj_obj]
  rw [hd, ← ι_map_η_comp_tensorUnitIso_hom (leftToMax i A.stage) k]
  refine Eq.symm ((congrArg _
    (tensorHom_tensorUnitIso_hom_comp_ι_map_leftUnitor_hom _).symm).trans ?_)
  rw [← MonoidalCategory.tensorHom_id, ← tensorHom_ι_map, tensorHom_comp_tensorHom_assoc,
    CategoryTheory.Functor.map_id, Category.id_comp]
  -- The two sides differ only in the names of the stages, which are equal by definition.
  rfl

/-- The inverse of the left unitor, followed by the tensor of the comparison of units with an arrow
from `A` to the image of an object of any one stage `k`, is that arrow followed by the inverse of
the left unitor of the stage `k`. -/
@[reassoc (attr := simp)]
theorem leftUnitor_inv_comp_tensorToStage (i : J) {X : F.obj (.mk k)} (f : A ⟶ (ι F k).obj X) :
    (leftUnitor i A).inv ≫ tensorToStage (tensorUnitIso F i k).hom f =
      f ≫ (ι F k).map (λ_ X).inv := by
  rw [Iso.inv_comp_eq, ← cancel_mono ((ι F k).map (λ_ X).hom)]
  simp only [tensorToStage_comp_ι_map_leftUnitor_hom, Category.assoc, Iso.inv_hom_id_map,
    Category.comp_id]

/-- The case `k = i` of `tensorToStage_comp_ι_map_leftUnitor_hom`, in the form that `simp` meets:
`tensorUnitIso_refl` rewrites the comparison of units to the identity first. -/
@[reassoc (attr := simp)]
theorem tensorToStage_id_comp_ι_map_leftUnitor_hom (i : J) {X : F.obj (.mk i)}
    (f : A ⟶ (ι F i).obj X) :
    tensorToStage (𝟙 _) f ≫ (ι F i).map (λ_ X).hom = (leftUnitor i A).hom ≫ f := by
  simpa only [tensorUnitIso_refl, Iso.refl_hom] using tensorToStage_comp_ι_map_leftUnitor_hom i f

/-- The case `k = i` of `leftUnitor_inv_comp_tensorToStage`, in the form that `simp` meets. -/
@[reassoc (attr := simp)]
theorem leftUnitor_inv_comp_tensorToStage_id (i : J) {X : F.obj (.mk i)} (f : A ⟶ (ι F i).obj X) :
    (leftUnitor i A).inv ≫ tensorToStage (𝟙 _) f = f ≫ (ι F i).map (λ_ X).inv := by
  simpa only [tensorUnitIso_refl, Iso.refl_hom] using leftUnitor_inv_comp_tensorToStage i f

-- Not a simp lemma: `tensor_map` rewrites the left-hand side first.
/-- The comparison between the tensor units of the stages `i` and `j` identifies the left unitors
for these units, naturally in the object of the 2-colimit. -/
@[reassoc]
theorem tensor_map_tensorUnitIso_hom_comp_leftUnitor_hom (i j : J) (f : A ⟶ B) :
    (tensor F).map (Prod.mkHom (tensorUnitIso F i j).hom f) ≫ (leftUnitor j B).hom =
      (leftUnitor i A).hom ≫ f := by
  -- The object `B` is `(ι F B.stage).obj B.obj` by definition only.
  have hB := tensorToStage_comp_ι_map_leftUnitor_hom j (k := B.stage) (X := B.obj) (A := B)
    (𝟙 ((ι F B.stage).obj B.obj))
  refine (congrArg _ ((Category.comp_id _).symm.trans hB.symm)).trans ?_
  rw [tensor_map_comp_tensorToStage_assoc, tensorUnitIso_hom_comp]
  refine Eq.trans ?_ (tensorToStage_comp_ι_map_leftUnitor_hom i (k := B.stage) (X := B.obj) f)
  exact congrArg (tensorToStage _ · ≫ _) (Category.comp_id f)

-- Not a simp lemma: `tensor_map` rewrites the left-hand side first.
/-- The left unitor is natural in the object of the 2-colimit. -/
@[reassoc]
theorem leftUnitor_naturality (i : J) (f : A ⟶ B) :
    (tensor F).map (Prod.mkHom (𝟙 ((ι F i).obj (𝟙_ (F.obj (.mk i))))) f) ≫
        (leftUnitor i B).hom =
      (leftUnitor i A).hom ≫ f := by
  simpa only [tensorUnitIso_refl, Iso.refl_hom] using
    tensor_map_tensorUnitIso_hom_comp_leftUnitor_hom i i f

-- Not tagged `simp`: this is the step from which `tensorToStage_comp_ι_map_rightUnitor_hom`,
-- the simp form in terms of `rightUnitor`, follows.
/-- The right unitors of two stages are compatible with the tensor of a colimit arrow and the
comparison between the images of the two tensor units. -/
@[reassoc]
theorem tensorHom_tensorUnitIso_hom_comp_ι_map_rightUnitor_hom {X : F.obj (.mk i)}
    {Y : F.obj (.mk j)} (f : (ι F i).obj X ⟶ (ι F j).obj Y) :
    tensorHom f (tensorUnitIso F i j).hom ≫ (ι F j).map (ρ_ Y).hom =
      (ι F i).map (ρ_ X).hom ≫ f := by
  -- `exists_homMk f`, stated with `i`, `j`, `X` and `Y` so that the rewrites below find them.
  obtain ⟨k, a, b, φ, rfl⟩ : ∃ (k : J) (a : i ⟶ k) (b : j ⟶ k)
      (φ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y), homMk a b φ = f :=
    exists_homMk f
  rw [tensorUnitIso_hom_eq_homMk F a b, tensorHom_homMk, ι_map_eq_homMk _ a, ι_map_eq_homMk _ b,
    homMk_comp_homMk, homMk_comp_homMk]
  congr 1
  -- Plan: write the right unitors of `i` and `j` as images of those of the stage `k`, cancel
  -- `μ ≫ δ` and `ε ≫ η`, then move `φ` across the unitor of `k` by naturality.
  rw [map_rightUnitor (F.map b.toLoc).toFunctor Y, map_rightUnitor (F.map a.toLoc).toFunctor X]
  simp only [Category.assoc, μ_δ_assoc]
  rw [← id_tensorHom, ← id_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.assoc, ε_η, Category.comp_id,
    Category.comp_id, ← MonoidalCategory.rightUnitor_naturality φ,
    ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.comp_id]

/-- The right unitor of the tensor bifunctor on the filtered 2-colimit, for the image of the tensor
unit of the stage `i`. It is given by the right unitor of a common stage of `i` and the object, and
`TauCeti.CategoryTheory.FilteredTwoColimit.tensorToStage_comp_ι_map_rightUnitor_hom` computes it
at any stage. -/
noncomputable def rightUnitor (i : J) (A : FilteredTwoColimit F) :
    (tensor F).obj (A, (ι F i).obj (𝟙_ (F.obj (.mk i)))) ≅ A :=
  (ι F (IsFiltered.max A.stage i)).mapIso
    (whiskerLeftIso ((F.map (leftToMax A.stage i).toLoc).toFunctor.obj A.obj)
      (εIso (F.map (rightToMax A.stage i).toLoc).toFunctor).symm ≪≫
        ρ_ ((F.map (leftToMax A.stage i).toLoc).toFunctor.obj A.obj)) ≪≫
    (ιCompIso (F := F) (leftToMax A.stage i)).app A.obj

/-- The tensor of an arrow from `A` to the image of an object of any one stage `k` with the
comparison of units, followed by the right unitor of the stage `k`, is the right unitor on the
2-colimit followed by that arrow. -/
@[reassoc (attr := simp)]
theorem tensorToStage_comp_ι_map_rightUnitor_hom (i : J) {X : F.obj (.mk k)}
    (f : A ⟶ (ι F k).obj X) :
    tensorToStage f (tensorUnitIso F i k).hom ≫ (ι F k).map (ρ_ X).hom =
      (rightUnitor i A).hom ≫ f := by
  have hd : (rightUnitor i A).hom ≫ f =
      (ι F _).map (_ ◁ η (F.map (rightToMax A.stage i).toLoc).toFunctor) ≫
      (ι F _).map (ρ_ ((F.map (leftToMax A.stage i).toLoc).toFunctor.obj A.obj)).hom ≫
        (ιCompIso (F := F) (leftToMax A.stage i)).hom.app A.obj ≫ f := by
    rw [← Functor.map_comp_assoc]
    -- `exact` unfolds `(rightUnitor i A).hom` to `(ι F _).map _ ≫ (ιCompIso _).hom.app _`, and
    -- `(εIso _).inv` to `η _`. These equalities hold by definition only, so `rw [Category.assoc]`
    -- does not see the inner composition.
    exact Category.assoc _ _ _
  rw [tensorToStage_def]
  dsimp only [ι_obj_stage, ι_obj_obj]
  rw [hd, ← ι_map_η_comp_tensorUnitIso_hom (rightToMax A.stage i) k]
  refine Eq.symm ((congrArg _
    (tensorHom_tensorUnitIso_hom_comp_ι_map_rightUnitor_hom _).symm).trans ?_)
  rw [← id_tensorHom, ← tensorHom_ι_map, tensorHom_comp_tensorHom_assoc,
    CategoryTheory.Functor.map_id, Category.id_comp]
  -- The two sides differ only in the names of the stages, which are equal by definition.
  rfl

/-- The inverse of the right unitor, followed by the tensor of an arrow from `A` to the image of an
object of any one stage `k` with the comparison of units, is that arrow followed by the inverse of
the right unitor of the stage `k`. -/
@[reassoc (attr := simp)]
theorem rightUnitor_inv_comp_tensorToStage (i : J) {X : F.obj (.mk k)} (f : A ⟶ (ι F k).obj X) :
    (rightUnitor i A).inv ≫ tensorToStage f (tensorUnitIso F i k).hom =
      f ≫ (ι F k).map (ρ_ X).inv := by
  rw [Iso.inv_comp_eq, ← cancel_mono ((ι F k).map (ρ_ X).hom)]
  simp only [tensorToStage_comp_ι_map_rightUnitor_hom, Category.assoc, Iso.inv_hom_id_map,
    Category.comp_id]

/-- The case `k = i` of `tensorToStage_comp_ι_map_rightUnitor_hom`, in the form that `simp` meets:
`tensorUnitIso_refl` rewrites the comparison of units to the identity first. -/
@[reassoc (attr := simp)]
theorem tensorToStage_id_comp_ι_map_rightUnitor_hom (i : J) {X : F.obj (.mk i)}
    (f : A ⟶ (ι F i).obj X) :
    tensorToStage f (𝟙 _) ≫ (ι F i).map (ρ_ X).hom = (rightUnitor i A).hom ≫ f := by
  simpa only [tensorUnitIso_refl, Iso.refl_hom] using tensorToStage_comp_ι_map_rightUnitor_hom i f

/-- The case `k = i` of `rightUnitor_inv_comp_tensorToStage`, in the form that `simp` meets. -/
@[reassoc (attr := simp)]
theorem rightUnitor_inv_comp_tensorToStage_id (i : J) {X : F.obj (.mk i)} (f : A ⟶ (ι F i).obj X) :
    (rightUnitor i A).inv ≫ tensorToStage f (𝟙 _) = f ≫ (ι F i).map (ρ_ X).inv := by
  simpa only [tensorUnitIso_refl, Iso.refl_hom] using rightUnitor_inv_comp_tensorToStage i f

-- Not a simp lemma: `tensor_map` rewrites the left-hand side first.
/-- The comparison between the tensor units of the stages `i` and `j` identifies the right unitors
for these units, naturally in the object of the 2-colimit. -/
@[reassoc]
theorem tensor_map_tensorUnitIso_hom_comp_rightUnitor_hom (i j : J) (f : A ⟶ B) :
    (tensor F).map (Prod.mkHom f (tensorUnitIso F i j).hom) ≫ (rightUnitor j B).hom =
      (rightUnitor i A).hom ≫ f := by
  -- The object `B` is `(ι F B.stage).obj B.obj` by definition only.
  have hB := tensorToStage_comp_ι_map_rightUnitor_hom j (k := B.stage) (X := B.obj) (A := B)
    (𝟙 ((ι F B.stage).obj B.obj))
  refine (congrArg _ ((Category.comp_id _).symm.trans hB.symm)).trans ?_
  rw [tensor_map_comp_tensorToStage_assoc, tensorUnitIso_hom_comp]
  refine Eq.trans ?_ (tensorToStage_comp_ι_map_rightUnitor_hom i (k := B.stage) (X := B.obj) f)
  exact congrArg (tensorToStage · _ ≫ _) (Category.comp_id f)

-- Not a simp lemma: `tensor_map` rewrites the left-hand side first.
/-- The right unitor is natural in the object of the 2-colimit. -/
@[reassoc]
theorem rightUnitor_naturality (i : J) (f : A ⟶ B) :
    (tensor F).map (Prod.mkHom f (𝟙 ((ι F i).obj (𝟙_ (F.obj (.mk i)))))) ≫
        (rightUnitor i B).hom =
      (rightUnitor i A).hom ≫ f := by
  simpa only [tensorUnitIso_refl, Iso.refl_hom] using
    tensor_map_tensorUnitIso_hom_comp_rightUnitor_hom i i f

end TauCeti.CategoryTheory.FilteredTwoColimit
