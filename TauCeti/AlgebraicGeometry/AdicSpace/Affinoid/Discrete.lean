/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Hom.Spa
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Plus.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Discrete

/-!
# The adic spectrum of a discrete ring

For a commutative ring `R`, considered as a discrete ring, `Spa(R, R)` is an adic space
(`TauCeti.AdicSpace.spaDiscrete`). Since every ring map out of a discrete ring is continuous,
Huber's description of the morphisms into an affinoid spectrum becomes
`Hom(X, Spa(R, R)) ≃ Hom(R, 𝒪_X⁺(X))` for every adic space `X`
(`TauCeti.AdicSpace.homSpaDiscreteEquiv`), naturally in `X`. The space `Spa(ℤ, ℤ)` is the terminal
adic space (`TauCeti.AdicSpace.isTerminalSpaInt`).

## Main definitions

* `TauCeti.AdicSpace.mapPlus`: the map `𝒪_Y⁺(Y) → 𝒪_X⁺(X)` of a morphism `X ⟶ Y`.
* `TauCeti.AdicSpace.spaDiscrete`: the adic space `Spa(R, R)` of a discrete ring `R`.
* `TauCeti.AdicSpace.homSpaDiscreteEquiv`: morphisms `X ⟶ Spa(R, R)` are ring maps
  `R → 𝒪_X⁺(X)`.
* `TauCeti.AdicSpace.isTerminalSpaInt`: `Spa(ℤ, ℤ)` is terminal.
* `TauCeti.AdicSpace.homSpaPolynomialEquiv`: morphisms `X ⟶ Spa(ℤ[T], ℤ[T])` are families of
  elements of `𝒪_X⁺(X)`, for any family `T` of variables.

## References

* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217
  (1994), 513–551, §2, Proposition 2.1(ii).
* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), Lecture 4, §4.1.
* `homSpaPolynomialEquiv` is the analogue of Mathlib's
  `AlgebraicGeometry.AffineSpace.toSpecMvPolyIntEquiv` for schemes.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AdicSpace

open Huber ValuationSpectrum

universe u v

/-! ### Integral global sections -/

variable {X Y Z : AdicSpace.{u}}

/-- The map `𝒪_Y⁺(Y) → 𝒪_X⁺(X)` on integral global sections of a morphism `X ⟶ Y` of adic
spaces. -/
noncomputable def mapPlus (f : X ⟶ Y) : Y.obj.plusSubring ⊤ →+* X.obj.plusSubring ⊤ :=
  f.hom.appTop.restrict _ _ fun _ hs ↦ f.hom.appTop_mem_plusSubring hs

/-- `mapPlus f` is the restriction of the global-sections map of `f`. -/
theorem coe_mapPlus_apply (f : X ⟶ Y) (s : Y.obj.plusSubring ⊤) :
    ((mapPlus f s).val : X.obj.toRingPresheafedSpace.presheaf.obj (Opposite.op ⊤)) =
      f.hom.appTop s.val :=
  (rfl)

/-- The identity morphism induces the identity on integral global sections. -/
@[simp]
theorem mapPlus_id (X : AdicSpace.{u}) : mapPlus (𝟙 X) = RingHom.id _ :=
  RingHom.ext fun s ↦ Subtype.ext <| (coe_mapPlus_apply _ _).trans <|
    DFunLike.congr_fun (PreAdicSpace.Hom.appTop_id X.obj) s.val

/-- A composite of morphisms induces the composite on integral global sections. -/
@[simp]
theorem mapPlus_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    mapPlus (f ≫ g) = (mapPlus f).comp (mapPlus g) :=
  RingHom.ext fun s ↦ Subtype.ext <| (coe_mapPlus_apply _ _).trans <|
    DFunLike.congr_fun (PreAdicSpace.Hom.appTop_comp f.hom g.hom) s.val

/-- The composition law `mapPlus_comp` on an element. -/
theorem mapPlus_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (s : Z.obj.plusSubring ⊤) :
    mapPlus (f ≫ g) s = mapPlus f (mapPlus g s) :=
  DFunLike.congr_fun (mapPlus_comp f g) s

/-! ### The adic space `Spa(R, R)` -/

variable (R : Type u) [CommRing R]

/-- The adic space `Spa(R, R)` of a commutative ring `R` with the discrete topology. -/
-- The body is exposed because the statement of `coe_homSpaDiscreteEquiv_apply` applies
-- `presentationLimitAppTop` to a morphism into this space.
@[expose] noncomputable def spaDiscrete : AdicSpace.{u} :=
  letI : UniformSpace R := ⊥
  haveI : DiscreteTopology R := ⟨rfl⟩
  ofPresentation (Pair.discrete R) (PairOfDefinition.discrete R) (by simp)
    (isSheaf_presentationLimitPresheaf_of_discreteTopology _ _)

variable {R}

/-- **Morphisms into `Spa(R, R)`**: for an adic space `X` and a discrete ring `R`, morphisms
`X ⟶ Spa(R, R)` correspond to ring homomorphisms `R → 𝒪_X⁺(X)`, by pullback of functions. -/
noncomputable def homSpaDiscreteEquiv (X : AdicSpace.{u}) :
    (X ⟶ spaDiscrete R) ≃ (R →+* X.obj.plusSubring ⊤) :=
  letI : UniformSpace R := ⊥
  haveI : DiscreteTopology R := ⟨rfl⟩
  haveI : DiscreteUniformity R := ⟨rfl⟩
  letI e := homSpaEquiv (PairOfDefinition.discrete R) (Pair.discrete R) (by simp) X
  { toFun f := (e f.hom).val.codRestrict _ fun a ↦ (e f.hom).property.2 a (by simp)
    invFun ψ := ObjectProperty.homMk (e.symm ⟨(Subring.subtype _).comp ψ,
      continuous_of_discreteTopology, fun a _ ↦ (ψ a).property⟩)
    left_inv f := by
      ext1
      exact e.symm_apply_apply f.hom
    right_inv ψ := by
      ext a
      exact congrArg (fun φ ↦ φ.val a) (e.apply_symm_apply _) }

/-- On an element `a` of `R`, `homSpaDiscreteEquiv` is the global-sections map. -/
theorem coe_homSpaDiscreteEquiv_apply (f : X ⟶ spaDiscrete R) (a : R) :
    letI : UniformSpace R := ⊥
    haveI : DiscreteTopology R := ⟨rfl⟩
    ((homSpaDiscreteEquiv X f a).val : X.obj.toRingPresheafedSpace.presheaf.obj (Opposite.op ⊤)) =
      presentationLimitAppTop (PairOfDefinition.discrete R) (Pair.discrete R).plus
        (Pair.discrete R).isRingOfIntegralElements.isPowerBounded_of_mem (by simp) f.hom a := by
  let _ : UniformSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have _ : DiscreteUniformity R := ⟨rfl⟩
  exact DFunLike.congr_fun (coe_homSpaEquiv_apply _ _ _ X f.hom) a

/-- `homSpaDiscreteEquiv` is natural in the adic space. -/
theorem homSpaDiscreteEquiv_comp (h : Y ⟶ X) (f : X ⟶ spaDiscrete R) :
    homSpaDiscreteEquiv Y (h ≫ f) = (mapPlus h).comp (homSpaDiscreteEquiv X f) := by
  let _ : UniformSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  ext a
  rw [coe_homSpaDiscreteEquiv_apply, RingHom.comp_apply, coe_mapPlus_apply,
    coe_homSpaDiscreteEquiv_apply]
  exact DFunLike.congr_fun (presentationLimitAppTop_comp _ _ _ _ h.hom f.hom) a

/-- `Spa(R, R)` is terminal if `R` is isomorphic to `ℤ`. The ring is a variable here because
`ULift ℤ` has a topology of its own, which differs syntactically from the one in `spaDiscrete`. -/
private noncomputable def isTerminalSpaDiscrete (e : R ≃+* ℤ) : IsTerminal (spaDiscrete R) :=
  letI : UniformSpace R := ⊥
  haveI : DiscreteTopology R := ⟨rfl⟩
  haveI : DiscreteUniformity R := ⟨rfl⟩
  letI u := uniqueHomSpaOfRingEquivInt (PairOfDefinition.discrete R) (Pair.discrete R) (by simp) e
  IsTerminal.ofUniqueHom (fun X ↦ ObjectProperty.homMk (u X).default) fun X f ↦ by
    ext1
    exact (u X).uniq f.hom

/-- **`Spa(ℤ, ℤ)` is the terminal adic space.** -/
noncomputable def isTerminalSpaInt : IsTerminal (spaDiscrete (ULift.{u} ℤ)) :=
  isTerminalSpaDiscrete ULift.ringEquiv

/-- `Spa(ℤ[T], ℤ[T])`, for variables `T` indexed by `σ`, represents the families indexed by `σ` of
integral global sections. -/
noncomputable def homSpaPolynomialEquiv (σ : Type v) (X : AdicSpace.{max u v}) :
    (X ⟶ spaDiscrete (MvPolynomial σ (ULift.{max u v} ℤ))) ≃ (σ → X.obj.plusSubring ⊤) :=
  (homSpaDiscreteEquiv X).trans
    { toFun φ := fun i ↦ φ (MvPolynomial.X i)
      invFun s := MvPolynomial.eval₂Hom (CommRingCat.isInitial.to (.of _)).hom s
      left_inv _ := MvPolynomial.ringHom_ext' (congrArg CommRingCat.Hom.hom <|
          CommRingCat.isInitial.hom_ext (CommRingCat.ofHom _) (CommRingCat.ofHom _))
        fun i ↦ MvPolynomial.eval₂Hom_X' _ _ i
      right_inv _ := funext fun i ↦ MvPolynomial.eval₂Hom_X' _ _ i }

/-- The family of a morphism `f` consists of the images of the variables under
`homSpaDiscreteEquiv X f`. -/
theorem homSpaPolynomialEquiv_apply {σ : Type v} {X : AdicSpace.{max u v}}
    (f : X ⟶ spaDiscrete (MvPolynomial σ (ULift.{max u v} ℤ))) (i : σ) :
    homSpaPolynomialEquiv σ X f i = homSpaDiscreteEquiv X f (MvPolynomial.X i) :=
  (rfl)

/-- `homSpaPolynomialEquiv` is natural in the adic space. -/
theorem homSpaPolynomialEquiv_comp {σ : Type v} {X Y : AdicSpace.{max u v}} (h : Y ⟶ X)
    (f : X ⟶ spaDiscrete (MvPolynomial σ (ULift.{max u v} ℤ))) (i : σ) :
    homSpaPolynomialEquiv σ Y (h ≫ f) i = mapPlus h (homSpaPolynomialEquiv σ X f i) := by
  simp only [homSpaPolynomialEquiv_apply, homSpaDiscreteEquiv_comp, RingHom.comp_apply]

end TauCeti.AdicSpace
