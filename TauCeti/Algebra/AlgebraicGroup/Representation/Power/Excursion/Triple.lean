/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Excursion.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.InsertPairing
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# The excursion operator at a triple product

Let `V` and `V'` be representations of `G^I` with an exact pairing. The coevaluation and the
evaluation give maps of representations of `G` from `V` to `V ⊠ V' ⊠ V` and back, on the diagonal of
`G^(I ⊕ I ⊕ I)`. This file shows that the excursion operator of `V ⊠ V' ⊠ V` at a concatenated tuple
`(x, y, z)`, with these maps at the two ends, is the excursion operator of `V` at `x * y⁻¹ * z`.
This relation expresses the operators at products and inverses of tuples through operators with more
legs.

## Main definitions

* `TauCeti.PowerRep.diagonalTripleIso`: the restriction of `V ⊠ W ⊠ X` to the diagonal is the tensor
  product of the three restrictions.
* `TauCeti.PowerRep.tripleInsert`: for a map `a : 𝟙 ⟶ V ⊗ W`, the insertion `X ⟶ V ⊠ W ⊠ X` on the
  diagonal.
* `TauCeti.PowerRep.tripleContract`: for a map `b : W ⊗ X ⟶ 𝟙`, the contraction `V ⊠ W ⊠ X ⟶ V` on
  the diagonal.

## Main results

* `TauCeti.DiagonalRepAction.map_tripleInsert_comp_ρ_comp_map_tripleContract`: for a group `Γ` and
  an exact pairing, the relation between the actions of `(x, y, z)` and of `x * y⁻¹ * z`.
* `TauCeti.PowerRepAction.RepLinear.excursion_mul_inv_mul`: the relation between the excursion
  operators, for a coherent action that is linear over a finite constant quotient of a split
  extension.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  proof of Theorem VIII.4.1, pp. 291–292, https://arxiv.org/abs/2102.13459.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  Lemma 10.1, equation (10.5), and Proposition 10.8 (iii), https://arxiv.org/abs/1209.5352.
-/

public section

open CategoryTheory MonoidalCategory CommHopfAlgCat WithConv TauCeti
open TauCeti.FGComoduleCat TauCeti.ConstantGroup Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.Monoidal

universe u v w x

namespace TauCeti

variable {R : Type u} [CommRing R] {H N : CommHopfAlgCat.{u} R}

namespace PowerRep

section TripleIso

variable {I J K : Type*} [Finite I] [Finite J] [Finite K]
  (V : PowerRep R H I) (W : PowerRep R H J) (X : PowerRep R H K)

/-- On the diagonal, the external tensor product of three representations is the tensor product of
their restrictions. -/
noncomputable def diagonalTripleIso :
    (diagonal R H (I ⊕ J ⊕ K)).obj (externalTensor V (externalTensor W X)) ≅
      (diagonal R H I).obj V ⊗ (diagonal R H J).obj W ⊗ (diagonal R H K).obj X :=
  diagonalExternalTensorIso V (externalTensor W X) ≪≫
    whiskerLeftIso _ (diagonalExternalTensorIso W X)

/-- The comparison `diagonalTripleIso` first separates the first factor, then the last two. -/
theorem diagonalTripleIso_hom : (diagonalTripleIso V W X).hom =
    (diagonalExternalTensorIso V (externalTensor W X)).hom ≫
      _ ◁ (diagonalExternalTensorIso W X).hom :=
  (rfl)

/-- The inverse of `diagonalTripleIso` first joins the last two factors, then the first one. -/
theorem diagonalTripleIso_inv : (diagonalTripleIso V W X).inv =
    _ ◁ (diagonalExternalTensorIso W X).inv ≫
      (diagonalExternalTensorIso V (externalTensor W X)).inv :=
  (rfl)

end TripleIso

section InsertContract

variable {I K : Type*} [Finite I] [Finite K]

/-- The map from `X` to `V ⊠ W ⊠ X` on the diagonal that inserts a map `a : 𝟙 ⟶ V ⊗ W` of
representations of `G^I` on the left of `X`. -/
noncomputable def tripleInsert {V W : PowerRep R H I} (a : 𝟙_ _ ⟶ V ⊗ W) (X : PowerRep R H K) :
    (diagonal R H K).obj X ⟶
      (diagonal R H (I ⊕ I ⊕ K)).obj (externalTensor V (externalTensor W X)) :=
  insertPairing (ε (diagonal R H I) ≫ (diagonal R H I).map a ≫ δ (diagonal R H I) V W) _ ≫
    (diagonalTripleIso V W X).inv

/-- The map from `V ⊠ W ⊠ X` to `V` on the diagonal that contracts the last two factors along a map
`b : W ⊗ X ⟶ 𝟙` of representations of `G^I`. -/
noncomputable def tripleContract (V : PowerRep R H K) {W X : PowerRep R H I} (b : W ⊗ X ⟶ 𝟙_ _) :
    (diagonal R H (K ⊕ I ⊕ I)).obj (externalTensor V (externalTensor W X)) ⟶
      (diagonal R H K).obj V :=
  (diagonalTripleIso V W X).hom ≫
    contractPairing _ (μ (diagonal R H I) W X ≫ (diagonal R H I).map b ≫ η (diagonal R H I))

/-- The defining formula of `tripleInsert`. -/
theorem tripleInsert_def {V W : PowerRep R H I} (a : 𝟙_ _ ⟶ V ⊗ W) (X : PowerRep R H K) :
    tripleInsert a X =
      insertPairing (ε (diagonal R H I) ≫ (diagonal R H I).map a ≫ δ (diagonal R H I) V W) _ ≫
        (diagonalTripleIso V W X).inv :=
  (rfl)

/-- The defining formula of `tripleContract`. -/
theorem tripleContract_def (V : PowerRep R H K) {W X : PowerRep R H I} (b : W ⊗ X ⟶ 𝟙_ _) :
    tripleContract V b = (diagonalTripleIso V W X).hom ≫
      contractPairing _
        (μ (diagonal R H I) W X ≫ (diagonal R H I).map b ≫ η (diagonal R H I)) :=
  (rfl)

end InsertContract

end PowerRep

variable {E : Type w} [Category.{x} E] [MonoidalCategory E] [Preadditive E] [Linear R E]

open PowerRep

namespace DiagonalRepAction

section Monoid

variable {Γ : Type v} [Monoid Γ] (D : DiagonalRepAction R H Γ E)

/-- On the value at a triple external tensor product, a concatenated tuple acts through the three
factors. -/
@[reassoc]
private theorem ρ_comp_map_diagonalTripleIso_hom {I J K : Type} [Finite I] [Finite J] [Finite K]
    (V : PowerRep R H I) (W : PowerRep R H J) (X : PowerRep R H K)
    (x : I → Γ) (y : J → Γ) (z : K → Γ) :
    (D.ρ _ (externalTensor V (externalTensor W X)) (Sum.elim x (Sum.elim y z))).asHom ≫
        D.functor.map (diagonalTripleIso V W X).hom ≫ δ D.functor _ _ ≫ _ ◁ δ D.functor _ _ =
      D.functor.map (diagonalTripleIso V W X).hom ≫ δ D.functor _ _ ≫ _ ◁ δ D.functor _ _ ≫
        ((D.ρ I V x).asHom ⊗ₘ (D.ρ J W y).asHom ⊗ₘ (D.ρ K X z).asHom) := by
  have hΦ : D.functor.map (diagonalTripleIso V W X).hom ≫ δ D.functor _ _ ≫
      _ ◁ δ D.functor _ _ =
        (D.functor.map (diagonalExternalTensorIso V (externalTensor W X)).hom ≫
          δ D.functor _ _) ≫ _ ◁ (D.functor.map (diagonalExternalTensorIso W X).hom ≫
            δ D.functor _ _) := by
    simp only [diagonalTripleIso_hom, Functor.map_comp, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, δ_natural_right_assoc]
  have h₁ := D.ρ_comp_map_diagonalExternalTensorIso_hom V (externalTensor W X) x (Sum.elim y z)
  have h₂ := D.ρ_comp_map_diagonalExternalTensorIso_hom W X y z
  rw [hΦ, ← Category.assoc (δ D.functor _ _), ← Category.assoc (D.functor.map _), hΦ]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h₂]
  simp only [Category.id_comp, Category.comp_id, Category.assoc]

variable {I K : Type} [Finite I] [Finite K]

/-- The value of the functor at `tripleInsert a X` inserts the image of `a` under `powerFunctor`. -/
@[reassoc]
private theorem map_tripleInsert_comp {V W : PowerRep R H I} (a : 𝟙_ _ ⟶ V ⊗ W)
    (X : PowerRep R H K) :
    D.functor.map (tripleInsert a X) ≫ D.functor.map (diagonalTripleIso V W X).hom ≫
        δ D.functor _ _ ≫ _ ◁ δ D.functor _ _ =
      insertPairing (X := D.functor.obj ((diagonal R H I).obj V))
        (Y := D.functor.obj ((diagonal R H I).obj W))
        (ε (D.powerFunctor I) ≫ (D.powerFunctor I).map a ≫ δ (D.powerFunctor I) V W).hom _ := by
  rw [tripleInsert_def, ← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, map_insertPairing]
  congr 1
  simp only [Functor.map_comp, Action.comp_hom, powerFunctor_ε_hom, powerFunctor_δ_hom,
    powerFunctor_map_hom, Functor.LaxMonoidal.comp_ε, Functor.OplaxMonoidal.comp_δ, Category.assoc]
  exact (Category.assoc _ _ _).symm

/-- The value of the functor at `tripleContract V b` contracts along the image of `b` under
`powerFunctor`. -/
private theorem map_tripleContract (V : PowerRep R H K) {W X : PowerRep R H I}
    (b : W ⊗ X ⟶ 𝟙_ _) :
    D.functor.map (tripleContract V b) = D.functor.map (diagonalTripleIso V W X).hom ≫
      δ D.functor _ _ ≫ _ ◁ δ D.functor _ _ ≫
        contractPairing (D.functor.obj ((diagonal R H K).obj V))
          (Y := D.functor.obj ((diagonal R H I).obj W))
          (Z := D.functor.obj ((diagonal R H I).obj X))
          (μ (D.powerFunctor I) W X ≫ (D.powerFunctor I).map b ≫ η (D.powerFunctor I)).hom := by
  have hb : (μ (D.powerFunctor I) W X ≫ (D.powerFunctor I).map b ≫ η (D.powerFunctor I)).hom =
      μ D.functor _ _ ≫ D.functor.map
        (μ (diagonal R H I) W X ≫ (diagonal R H I).map b ≫ η (diagonal R H I)) ≫
          η D.functor := by
    simp only [Functor.map_comp, Action.comp_hom, powerFunctor_η_hom, powerFunctor_μ_hom,
      powerFunctor_map_hom, Functor.OplaxMonoidal.comp_η, Functor.LaxMonoidal.comp_μ,
      Category.assoc]
    exact Category.assoc _ _ _
  rw [hb, ← map_contractPairing, tripleContract_def, Functor.map_comp]
  simp only [whiskerLeft_δ_μ_assoc, δ_μ_assoc]

end Monoid

variable {Γ : Type v} [Group Γ] (D : DiagonalRepAction R H Γ E) {I : Type} [Finite I]

/-- **The triple relation for the actions.** For an exact pairing of `V` and `V'`, the composite of
the insertion of the coevaluation, the action of the concatenated tuple `(x, y, z)` on the value at
`V ⊠ V' ⊠ V` and the contraction along the evaluation is the action of `x * y⁻¹ * z` on the value
at `V`. -/
@[reassoc]
theorem map_tripleInsert_comp_ρ_comp_map_tripleContract (V V' : PowerRep R H I) [ExactPairing V V']
    (x y z : I → Γ) :
    D.functor.map (tripleInsert (η_ V V') V) ≫
        (D.ρ _ (externalTensor V (externalTensor V' V)) (Sum.elim x (Sum.elim y z))).asHom ≫
          D.functor.map (tripleContract V (ε_ V V')) =
      (D.ρ I V (x * y⁻¹ * z)).asHom := by
  let := (D.powerFunctor I).mapExactPairing V V'
  have key := Action.coefficient_externalProduct_sumElim_eq_mul_inv_mul
    ((D.powerFunctor I).obj V) ((D.powerFunctor I).obj V') (𝟙 _) (𝟙 _) x y z
  simp only [Action.coefficient_def, Action.externalProduct_ρ, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Category.id_comp, Category.comp_id] at key
  rw [Functor.mapExactPairing_coevaluation, Functor.mapExactPairing_evaluation] at key
  rw [map_tripleContract, ρ_comp_map_diagonalTripleIso_hom_assoc, map_tripleInsert_comp_assoc]
  -- The objects of `key` are values of `powerFunctor`, which unfold to the objects of the goal.
  -- So the two formulas are applied as terms: `rw` does not find them up to this unfolding.
  exact (congrArg₂ (fun a b ↦ a ≫ _ ≫ b) (insertPairing_def _ _)
    (contractPairing_def _ _)).trans key

end DiagonalRepAction

namespace PowerRepAction.RepLinear

variable {Γ : Type v} [Group Γ] {T : PowerRepAction R H Γ E} {Q : Type u} [Group Q] [Finite Q]
  {n : H ⟶ N} {p : .of R (coordinateRing R Q) ⟶ H} {s : Q →* WithConv (H →ₐ[R] R)}
  {q : Γ →* WithConv (coordinateRing R Q →ₐ[R] R)} (L : T.RepLinear p q)
  {ρ : Representation R Q N} (h : IsSplitExtension n.hom s ρ)
  (hp : ∀ y x, n.hom.restrictMulRight (s y) (p.hom x) = algebraMap R N (eval R Q y x))
  {I : Type} [Finite I]

/-- **The excursion operator at a product `x * y⁻¹ * z`.** For an exact pairing of `V` and `V'`, the
operator of `V` at `x * y⁻¹ * z` is the operator of `V ⊠ V' ⊠ V` at the concatenated tuple
`(x, y, z)`. The maps at the two ends are composed with the insertion of the coevaluation and the
contraction along the evaluation. -/
theorem excursion_mul_inv_mul (V V' : PowerRep R H I) [ExactPairing V V'] (x y z : I → Γ)
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V)
    (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _) :
    L.excursion h hp (externalTensor V (externalTensor V' V)) (Sum.elim x (Sum.elim y z))
        (α ≫ (repRestrictProjective n).map (tripleInsert (η_ V V') V))
        ((repRestrictProjective n).map (tripleContract V (ε_ V V')) ≫ β) =
      L.excursion h hp V (x * y⁻¹ * z) α β := by
  apply End.ext
  rw [asHom_excursion_eq_extension, asHom_excursion_eq_extension, ← Category.assoc _ α,
    extension_comp, extension_map, Category.assoc _ β, extension_comp, extension_map]
  have key := T.toDiagonalRepAction.map_tripleInsert_comp_ρ_comp_map_tripleContract V V' x y z
  simp only [Category.assoc]
  exact congrArg (fun t ↦ ε (T.underlying Unit) ≫ L.extension h hp (𝟙_ _) _
    (η (repRestrictProjective n) ≫ α) ≫ t) ((reassoc_of% key) _)

end PowerRepAction.RepLinear

end TauCeti
