/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.TwoMorphism
public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Restriction
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Homotopy
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Lifting
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Prism.Comma
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.SimplicialSet.RelativeExtension
import TauCeti.CategoryTheory.Monoidal.Closed.Basic
import TauCeti.CategoryTheory.Bicategory.Adjunction.Strict

/-!
# Left adjoints of inclusions of full subcategories
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite

namespace SSet

namespace slice

variable {K C : SSet.{u}} [Quasicategory C] {z : K _⦋0⦌}

/-- Let `z` be an initial vertex of the shape of a diagram in a quasicategory. A cone is a limit
cone exactly when its edge at `z` is an equivalence. -/
theorem isLimit_iff_isEquivalence_edge_of_isInitialVertex (hz : K.IsInitialVertex z) {p : K ⟶ C}
    (c : (slice p) _⦋0⦌) : IsLimit p c ↔ (edge c z).IsEquivalence := by
  rw [isLimit_iff, ← isTerminalVertex_iff_of_rlp_monomorphisms
    (rlp_map_of_leftAnodyneExtensions p hz.leftAnodyneExtensions_const), ← isLimit_iff,
    isLimit_map_const_iff_isEquivalence_edge]

/-- A diagram in a quasicategory whose shape has an initial vertex has a limit. -/
theorem exists_isLimit_of_isInitialVertex (hz : K.IsInitialVertex z) (p : K ⟶ C) :
    ∃ c, IsLimit p c := by
  obtain ⟨c, hc⟩ : ∃ c, IsLimit (const z ≫ p : Δ[0] ⟶ C) c := by
    rw [const_comp]
    exact exists_isLimit_const _
  have h := rlp_map_of_leftAnodyneExtensions p hz.leftAnodyneExtensions_const
  obtain ⟨d, rfl⟩ := exists_app_eq_of_rlp h c
  exact ⟨d, (isTerminalVertex_iff_of_rlp_monomorphisms h _).1 hc⟩

end slice

section

variable {B D : SSet.{u}} [Quasicategory B] [Quasicategory D] {G G' : B ⟶ D}

/-- **Homotopies into a right Kan extension.** Let `S` be a subcomplex of a quasicategory `B` and
`G'` a map to a quasicategory all of whose pointwise cones along `S` are limit cones. Every homotopy
from the restriction of a map `G` to the restriction of `G'` extends to a homotopy from `G` to
`G'`. -/
theorem exists_homotopy_whiskerRight_ι_eq {S : B.Subcomplex}
    (hG' : ∀ b, slice.IsLimit _ (comma.pointwiseCone S.ι b G' rfl))
    (α : Homotopy (S.ι ≫ G) (S.ι ≫ G')) : ∃ β : Homotopy G G', S.ι ▷ Δ[1] ≫ β.h = α.h := by
  let e := (ihomEdgeEquiv _ _).symm α
  obtain ⟨t, ht₀, ht₁⟩ : ∃ t : (∂Δ[1] : SSet.{u}) ⟶ (ihom B).obj D,
      boundary.ι 0 ≫ t = yonedaEquiv.symm ((ihomObj₀Equiv B D).symm G') ∧
        boundary.ι 1 ≫ t = yonedaEquiv.symm ((ihomObj₀Equiv B D).symm G) :=
    ⟨_, boundary.ι_zero_comp_descOne _ _, boundary.ι_one_comp_descOne _ _⟩
  have w : t ≫ (pre S.ι).app D = ∂Δ[1].ι ≫ yonedaEquiv.symm e.edge := by
    refine boundary.hom_ext fun i ↦ ?_
    rw [boundary.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
    fin_cases i
    · refine Eq.trans ?_ (congrArg yonedaEquiv.symm e.tgt_eq).symm
      change boundary.ι 0 ≫ t ≫ _ = _
      rw [reassoc_of% ht₀, yonedaEquiv_symm_comp, pre_app_app_ihomObj₀Equiv_symm]
    · refine Eq.trans ?_ (congrArg yonedaEquiv.symm e.src_eq).symm
      change boundary.ι 1 ≫ t ≫ _ = _
      rw [reassoc_of% ht₁, yonedaEquiv_symm_comp, pre_app_app_ihomObj₀Equiv_symm]
  obtain ⟨l, h₁, h₂⟩ := exists_lift_pre_of_exists_extension_unionProd S ∂Δ[1] t _ w
    fun f hf _ ↦ comma.exists_extension_unionProd_boundary S f fun x ↦ by
      have hv : boundary.vertex 0 (Fin.last 1) = yonedaEquiv (boundary.ι (0 : Fin 2)) := by
        have := boundary.map_const_yonedaEquiv_ι (n := 0) 0 0
        rw [SimplexCategory.const_eq_id, op_id, Functor.map_id] at this
        exact this.symm
      have hG : G' = lift (𝟙 B) (const (boundary.vertex 0 (Fin.last 1))) ≫
          Subcomplex.unionProd.ι₁ S _ ≫ f := by
        rw [hf, ← ihomObj₀Equiv_app, hv, ← yonedaEquiv_comp, ht₀, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
      rw [← hG]
      exact hG' x
  have hl (i : Fin 2) : yonedaEquiv.symm (((ihom B).obj D).δ i (yonedaEquiv l)) =
      boundary.ι i ≫ t := by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← h₁, boundary.ι_ι_assoc]
  let e' : Edge ((ihomObj₀Equiv B D).symm G) ((ihomObj₀Equiv B D).symm G') :=
    Edge.mk (yonedaEquiv l) (yonedaEquiv.symm.injective ((hl 1).trans ht₁))
      (yonedaEquiv.symm.injective ((hl 0).trans ht₀))
  refine ⟨ihomEdgeEquiv _ _ e', curry_injective ?_⟩
  rw [ihomEdgeEquiv_apply_h, ← curry_pre_app, curry_uncurry]
  change yonedaEquiv.symm (yonedaEquiv l) ≫ _ = _
  rw [Equiv.symm_apply_apply, h₂]
  exact (congrArg yonedaEquiv.symm (ihomEdgeEquiv_symm_apply_edge _ _ α)).trans
    (Equiv.symm_apply_apply _ _)

/-- **Homotopies between right Kan extensions.** Two homotopies between right Kan extensions along
a full subcategory of a quasicategory, with values in a quasicategory, represent the same morphism
in the homotopy category of `Fun(B, D)` if they agree on the full subcategory. -/
theorem homMk_ihomEdgeEquiv_symm_eq_of_whiskerRight_ι_eq {P : B _⦋0⦌ → Prop}
    (hG : ∀ b, slice.IsLimit _ (comma.pointwiseCone (B.fullEnhancedSubcategory P).ι b G rfl))
    (hG' : ∀ b, slice.IsLimit _ (comma.pointwiseCone (B.fullEnhancedSubcategory P).ι b G' rfl))
    {β β' : Homotopy G G'} (h : (B.fullEnhancedSubcategory P).ι ▷ Δ[1] ≫ β.h =
      (B.fullEnhancedSubcategory P).ι ▷ Δ[1] ≫ β'.h) :
    HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm β) =
      HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm β') := by
  let R := rightKanExtensions D (B.fullEnhancedSubcategory P).ι
  have : IsFullyFaithful (rightKanExtensions.restriction D (B.fullEnhancedSubcategory P).ι) :=
    .of_rlp_monomorphisms (rightKanExtensions.rlp_restriction D P)
  have hm {T : B ⟶ D}
      (hT : ∀ b, slice.IsLimit _ (comma.pointwiseCone (B.fullEnhancedSubcategory P).ι b T rfl)) :=
    mem_rightKanExtensions_iff.2 hT
  simp only [rightKanExtensions_def, mem_fullEnhancedSubcategory_obj_zero_iff] at hm
  let ε (γ : Homotopy G G') : Edge (X := (R : SSet))
      ⟨_, mem_rightKanExtensions_iff.2 hG⟩
      ⟨_, mem_rightKanExtensions_iff.2 hG'⟩ :=
    Edge.mk ⟨((ihomEdgeEquiv _ _).symm γ).edge, by
      rw [show R = _ from rightKanExtensions_def, Edge.mem_fullEnhancedSubcategory_obj_iff]
      exact ⟨hm hG, hm hG'⟩⟩
      (Subtype.ext (Edge.src_eq _)) (Subtype.ext (Edge.tgt_eq _))
  have hε : HomotopyCategory.homMk (ε β) = HomotopyCategory.homMk (ε β') := by
    refine HomotopyCategory.homMk_eq_of_homMk_map_eq
      (rightKanExtensions.restriction D (B.fullEnhancedSubcategory P).ι) (congrArg _ ?_)
    ext
    refine Subtype.ext ?_
    simp only [Edge.map_edge, rightKanExtensions.restriction_app_coe]
    change ((pre _).app D).app _ (yonedaEquiv (curry β.h)) =
      ((pre _).app D).app _ (yonedaEquiv (curry β'.h))
    rw [← yonedaEquiv_comp, ← yonedaEquiv_comp, curry_pre_app, curry_pre_app, h]
  exact congrArg (fun φ ↦ (mapHomotopyCategory R.ι).map φ) hε

end

end SSet

namespace CategoryTheory.Bicategory.Adjunction

open SSet SSet.QCat SSet.Homotopy Bicategory

/-- An adjunction of quasicategories from homotopies that represent the unit and the counit and
satisfy the two triangle identities in the homotopy categories of the functor quasicategories. -/
noncomputable def ofHomotopies {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (H : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom)) (J : Homotopy (G.hom ≫ F.hom) (𝟙 D.obj))
    (hl : homotopyClass₂ (f := F) (g := F ≫ G ≫ F) (H.postcomp F.hom) ≫
      homotopyClass₂ (f := F ≫ G ≫ F) (g := F) (J.precomp F.hom) = 𝟙 F)
    (hr : homotopyClass₂ (f := G) (g := G ≫ F ≫ G) (H.precomp G.hom) ≫
      homotopyClass₂ (f := G ≫ F ≫ G) (g := G) (J.postcomp G.hom) = 𝟙 G) :
    Bicategory.Adjunction F G where
  unit := homotopyClass₂ (f := 𝟙 C) (g := F ≫ G) H
  counit := homotopyClass₂ (f := G ≫ F) (g := 𝟙 D) J
  left_triangle := by
    have h₁ := homotopyClass₂_postcomp (f := 𝟙 C) (g := F ≫ G) H F
    have h₂ := homotopyClass₂_precomp (f := G ≫ F) (g := 𝟙 D) J F
    rw [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      eqToHom_trans]
    erw [leftZigzag_eq, associator_hom_eq_id, ← h₁, ← h₂]
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans hl
  right_triangle := by
    have h₁ := homotopyClass₂_precomp (f := 𝟙 C) (g := F ≫ G) H G
    have h₂ := homotopyClass₂_postcomp (f := G ≫ F) (g := 𝟙 D) J G
    rw [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      eqToHom_trans]
    erw [rightZigzag_eq, associator_inv_eq_id, ← h₁, ← h₂]
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans hr

end CategoryTheory.Bicategory.Adjunction

namespace SSet.QCat

open SSet.Homotopy

private lemma homotopyClass₂_comp_eq_of_h_eq {X Y : QCat.{u}} {f g : X ⟶ Y} (hg : g = f)
    (H : Homotopy f.hom g.hom) (J : Homotopy g.hom f.hom) (hJ : J.h = fst _ _ ≫ f.hom)
    (K : Homotopy f.hom f.hom) (hK : H.h = K.h) :
    homotopyClass₂ H ≫ homotopyClass₂ J = homotopyClass₂ K := by
  subst hg
  obtain rfl : H = K := RelativeMorphism.Homotopy.ext hK
  rw [homotopyClass₂_eq_id J hJ, Category.comp_id]

/-- **Reflections from pointwise initial vertices.** -/
theorem exists_adjunction_fullEnhancedSubcategory_ι {C : QCat.{u}} {P : C.obj _⦋0⦌ → Prop}
    (h : ∀ c, ∃ z, (comma (C.obj.fullEnhancedSubcategory P).ι c).IsInitialVertex z) :
    ∃ (L : C ⟶ ⟨(C.obj.fullEnhancedSubcategory P : SSet), inferInstance⟩)
      (_ : Bicategory.Adjunction L (ObjectProperty.homMk (C.obj.fullEnhancedSubcategory P).ι)),
      (C.obj.fullEnhancedSubcategory P).ι ≫ L.hom = 𝟙 _ := by
  let S := C.obj.fullEnhancedSubcategory P
  obtain ⟨L, hL, hlim⟩ := exists_forall_isLimit_pointwiseCone_fullEnhancedSubcategory_ι
    (F := 𝟙 (S : SSet)) fun c _ ↦
      slice.exists_isLimit_of_isInitialVertex (h c).choose_spec _
  have hlim' (c) : slice.IsLimit _ (comma.pointwiseCone S.ι c (L ≫ S.ι) rfl) := by
    obtain ⟨z, hz⟩ := h c
    rw [slice.isLimit_iff_isEquivalence_edge_of_isInitialVertex hz]
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
      (((slice.isLimit_iff_isEquivalence_edge_of_isInitialVertex hz _).1 (hlim c)).map S.ι)
    simp [slice.edge_edge, ← yonedaEquiv_comp]
  have hlimL (c) : slice.IsLimit _ (comma.pointwiseCone S.ι c L rfl) := by
    obtain ⟨z, hz⟩ := h c
    rw [slice.isLimit_iff_isEquivalence_edge_of_isInitialVertex hz]
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
      ((slice.isLimit_iff_isEquivalence_edge_of_isInitialVertex hz _).1 (hlim c))
    simp [slice.edge_edge]
  obtain ⟨η, hη⟩ := exists_homotopy_whiskerRight_ι_eq (G := 𝟙 C.obj) hlim'
    (.mk' (fst _ _ ≫ S.ι) (by simp) (by rw [reassoc_of% hL]; simp))
  have hη : S.ι ▷ Δ[1] ≫ η.h = fst _ _ ≫ S.ι := hη
  let A : QCat.{u} := ⟨(S : SSet), inferInstance⟩
  let ι' : A ⟶ C := ObjectProperty.homMk S.ι
  let L' : C ⟶ A := ObjectProperty.homMk L
  have hL' : ι' ≫ L' = 𝟙 A := by ext1; exact hL
  let ε : Homotopy (S.ι ≫ L) (𝟙 (S : SSet)) :=
    .mk' (fst _ _) (by simpa using hL.symm) (by simp)
  let K : Homotopy L L := .mk' (η.h ≫ L) (by rw [reassoc_of% η.h₀, Category.id_comp])
    (by rw [reassoc_of% η.h₁, hL, Category.comp_id])
  have hK : homotopyClass₂ (f := L') (g := L') K = 𝟙 L' := by
    rw [← homotopyClass₂_id, homotopyClass₂_eq_iff]
    refine homMk_ihomEdgeEquiv_symm_eq_of_whiskerRight_ι_eq hlimL hlimL ?_
    rw [ihomEdgeEquiv_id_h]
    change S.ι ▷ Δ[1] ≫ η.h ≫ L = S.ι ▷ Δ[1] ≫ fst _ _ ≫ L
    rw [reassoc_of% hη, whiskerRight_fst_assoc]
  refine ⟨L', .ofHomotopies (F := L') (G := ι') η ε ?_ ?_, hL⟩
  · refine (homotopyClass₂_comp_eq_of_h_eq (f := L') (g := L' ≫ ι' ≫ L')
      (by rw [hL']; rfl) _ _ ?_ K rfl).trans hK
    change L ▷ Δ[1] ≫ fst _ _ = fst _ _ ≫ L
    simp
  · refine (homotopyClass₂_comp_eq_of_h_eq (f := ι') (g := ι' ≫ L' ≫ ι')
      (by rw [← Category.assoc, hL']; rfl) _ _ rfl (.mk' (fst _ _ ≫ S.ι) (by simp) (by simp))
      hη).trans (homotopyClass₂_eq_id _ rfl)

end SSet.QCat
