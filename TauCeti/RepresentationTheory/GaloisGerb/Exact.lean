/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Biproducts
public import TauCeti.RepresentationTheory.GaloisGerb.Cokernel
public import TauCeti.RepresentationTheory.GaloisGerb.Kernel
public import TauCeti.Algebra.Category.EquivariantModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Preadditive.LeftExact
import TauCeti.RepresentationTheory.GaloisGerb.Abelian
import TauCeti.RepresentationTheory.GaloisGerb.MonoEpi

/-!
# Exactness of functors of gerb representations

The functor `GroupExtension.GerbRep.forgetToEquivariant` forgets the weight decomposition. It
preserves finite limits and finite colimits. Its composite with
`TauCeti.EquivariantModuleCat.forget` to `K`-modules then does so by
`CategoryTheory.Limits.comp_preservesFiniteLimits` and its dual.

The kernel and the cokernel of a morphism of gerb representations have the linear kernel and the
linear quotient as underlying modules. The forgetful functor to `K`-modules reflects these limits
and colimits.

For an additive functor between two categories of gerb representations, finite limits and finite
colimits can be tested on short exact sequences of the underlying linear maps.

## Main results

* `CategoryTheory.ShortComplex.gerbRep_exact_iff_function_exact`: a short complex of gerb
  representations is exact exactly when its underlying linear maps are exact.
* `CategoryTheory.Functor.gerbRep_preservesFiniteLimits_of_exact` and
  `CategoryTheory.Functor.gerbRep_preservesFiniteColimits_of_exact`: an additive functor between
  categories of gerb representations preserves finite limits, or finite colimits, if it preserves
  left exactness, or right exactness, of the underlying linear maps.

## References

* R. Kottwitz, *B(G) for all local and global fields* (2014), §2.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti

namespace GroupExtension.GerbRep

universe f k x e v

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {rho : Representation ℤ (K ≃ₐ[F] K) X}
    {V W : GerbRep.{f, k, x, e, v} S rho}

/-- Forgetting the weights preserves the kernel of each morphism. -/
instance forgetToEquivariant_preservesKernel (u : V ⟶ W) :
    PreservesLimit (parallelPair u 0) (forgetToEquivariant S rho) := by
  let := MulSemiringAction.compHom K S.rightHom
  let G := EquivariantModuleCat.forget.{v} K E
  have : PreservesLimit (parallelPair u 0) (forgetToEquivariant S rho ⋙ G) := by
    apply preservesLimit_of_preserves_limit_cone (isLimitKernelFork u)
    refine (isLimitMapConeForkEquiv' _ (kernelι_comp u)).symm ?_
    exact IsLimit.ofIsoLimit (ModuleCat.kernelIsLimit (G.map u.hom))
      (Fork.ext (Iso.refl _) (by ext x; exact kernelι_apply u x))
  have := reflectsLimit_of_reflectsIsomorphisms (parallelPair u 0 ⋙ forgetToEquivariant S rho) G
  exact preservesLimit_of_reflects_of_preserves (forgetToEquivariant S rho) G

/-- Forgetting the weights preserves the cokernel of each morphism. -/
instance forgetToEquivariant_preservesCokernel (u : V ⟶ W) :
    PreservesColimit (parallelPair u 0) (forgetToEquivariant S rho) := by
  let := MulSemiringAction.compHom K S.rightHom
  let G := EquivariantModuleCat.forget.{v} K E
  have : PreservesColimit (parallelPair u 0) (forgetToEquivariant S rho ⋙ G) := by
    apply preservesColimit_of_preserves_colimit_cocone (cokernelIsColimit u)
    refine (isColimitMapCoconeCoforkEquiv' _ (comp_cokernelπ u)).symm ?_
    exact IsColimit.ofIsoColimit (ModuleCat.cokernelIsColimit (G.map u.hom))
      (Cofork.ext (Iso.refl _) (by ext w; exact (cokernelπ_apply u w).symm))
  have := reflectsColimit_of_reflectsIsomorphisms (parallelPair u 0 ⋙ forgetToEquivariant S rho) G
  exact preservesColimit_of_reflects_of_preserves (forgetToEquivariant S rho) G

/-- Forgetting the weights preserves finite limits. -/
instance : PreservesFiniteLimits (forgetToEquivariant.{f, k, x, e, v} S rho) :=
  have := hasBinaryBiproducts_of_finite_biproducts (GerbRep.{f, k, x, e, v} S rho)
  have : HasEqualizers (GerbRep.{f, k, x, e, v} S rho) :=
    Preadditive.hasEqualizers_of_hasKernels
  Functor.preservesFiniteLimits_of_preservesKernels _

/-- Forgetting the weights preserves finite colimits. -/
instance : PreservesFiniteColimits (forgetToEquivariant.{f, k, x, e, v} S rho) :=
  have := hasBinaryBiproducts_of_finite_biproducts (GerbRep.{f, k, x, e, v} S rho)
  have : HasCoequalizers (GerbRep.{f, k, x, e, v} S rho) :=
    Preadditive.hasCoequalizers_of_hasCokernels
  Functor.preservesFiniteColimits_of_preservesCokernels _

end GroupExtension.GerbRep

namespace CategoryTheory.ShortComplex

universe f k x e v

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {rho : Representation ℤ (K ≃ₐ[F] K) X}

/-- A short complex of gerb representations is exact exactly when the underlying linear maps are
exact. -/
theorem gerbRep_exact_iff_function_exact
    (T : ShortComplex (GroupExtension.GerbRep.{f, k, x, e, v} S rho)) :
    letI := MulSemiringAction.compHom K S.rightHom
    T.Exact ↔ Function.Exact T.f.hom.hom T.g.hom.hom := by
  let := MulSemiringAction.compHom K S.rightHom
  let G := GroupExtension.GerbRep.forgetToEquivariant S rho ⋙ EquivariantModuleCat.forget.{v} K E
  have := comp_preservesFiniteLimits (GroupExtension.GerbRep.forgetToEquivariant S rho)
    (EquivariantModuleCat.forget.{v} K E)
  have := comp_preservesFiniteColimits (GroupExtension.GerbRep.forgetToEquivariant S rho)
    (EquivariantModuleCat.forget.{v} K E)
  rw [← T.exact_map_iff_of_faithful G, ShortExact.moduleCat_exact_iff_function_exact]
  -- The forgetful functors retain the underlying linear maps.
  exact Iff.rfl

end CategoryTheory.ShortComplex

namespace GroupExtension.GerbRep

universe f k x e v

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {rho : Representation ℤ (K ≃ₐ[F] K) X}

section Functor

universe f' k' x' e' v'

variable {F' : Type f'} {K' : Type k'} {X' : Type x'} {E' : Type e'}
    [Field F'] [Field K'] [Algebra F' K'] [AddCommGroup X'] [Group E']
    {S' : GroupExtension (Multiplicative X' →* K'ˣ) E' (K' ≃ₐ[F'] K')}
    [DecidableEq X'] {rho' : Representation ℤ (K' ≃ₐ[F'] K') X'}
    (G : GerbRep.{f, k, x, e, v} S rho ⥤ GerbRep.{f', k', x', e', v'} S' rho') [G.Additive]

/-- An additive functor between categories of gerb representations preserves finite limits if,
whenever `f` is injective, `g` is surjective and `f`, `g` are exact on vectors, `G.map f` is
injective and `G.map f`, `G.map g` are exact on vectors. -/
theorem _root_.CategoryTheory.Functor.gerbRep_preservesFiniteLimits_of_exact
    (h : letI := MulSemiringAction.compHom K S.rightHom
      letI := MulSemiringAction.compHom K' S'.rightHom
      ∀ {U V W : GerbRep.{f, k, x, e, v} S rho} (f : U ⟶ V) (g : V ⟶ W),
        Function.Injective f.hom.hom → Function.Exact f.hom.hom g.hom.hom →
          Function.Surjective g.hom.hom →
            Function.Injective (G.map f).hom.hom ∧
              Function.Exact (G.map f).hom.hom (G.map g).hom.hom) :
    PreservesFiniteLimits G := by
  refine G.preservesFiniteLimits_iff_forall_exact_map_and_mono.2 fun T hT ↦ ?_
  have := hT.mono_f
  have := hT.epi_g
  obtain ⟨h₁, h₂⟩ := h T.f T.g ((mono_iff_injective T.f).1 inferInstance)
    (T.gerbRep_exact_iff_function_exact.1 hT.exact) ((epi_iff_surjective T.g).1 inferInstance)
  exact ⟨(T.map G).gerbRep_exact_iff_function_exact.2 h₂, (mono_iff_injective _).2 h₁⟩

/-- An additive functor between categories of gerb representations preserves finite colimits if,
whenever `f` is injective, `g` is surjective and `f`, `g` are exact on vectors, `G.map g` is
surjective and `G.map f`, `G.map g` are exact on vectors. -/
theorem _root_.CategoryTheory.Functor.gerbRep_preservesFiniteColimits_of_exact
    (h : letI := MulSemiringAction.compHom K S.rightHom
      letI := MulSemiringAction.compHom K' S'.rightHom
      ∀ {U V W : GerbRep.{f, k, x, e, v} S rho} (f : U ⟶ V) (g : V ⟶ W),
        Function.Injective f.hom.hom → Function.Surjective g.hom.hom →
          Function.Exact f.hom.hom g.hom.hom →
            Function.Surjective (G.map g).hom.hom ∧
              Function.Exact (G.map f).hom.hom (G.map g).hom.hom) :
    PreservesFiniteColimits G := by
  refine G.preservesFiniteColimits_iff_forall_exact_map_and_epi.2 fun T hT ↦ ?_
  have := hT.mono_f
  have := hT.epi_g
  obtain ⟨h₁, h₂⟩ := h T.f T.g ((mono_iff_injective T.f).1 inferInstance)
    ((epi_iff_surjective T.g).1 inferInstance)
    (T.gerbRep_exact_iff_function_exact.1 hT.exact)
  exact ⟨(T.map G).gerbRep_exact_iff_function_exact.2 h₂, (epi_iff_surjective _).2 h₁⟩

end Functor

end GroupExtension.GerbRep
