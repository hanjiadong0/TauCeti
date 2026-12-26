/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DualAction.FundamentalGroup
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.RepresentationTheory.Coinvariants.Permutation
import TauCeti.RepresentationTheory.Coinvariants.Torsion
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Coinvariants of the fundamental group of a Levi subgroup

Let `b` be a base of an integral root pairing with cocharacter lattice `N`, and `J` a set of simple
indices. The lattice `N ⧸ ℤΦ_J^∨` is the algebraic fundamental group of the standard Levi subgroup
of type `J`. For a finite group `Γ` acting on the root datum and preserving the base and `J`, the
kernel of the map from the `Γ`-coinvariants of this lattice to those of `N ⧸ ℤΦ^∨` is torsion-free.

## Main results

* `RootPairing.Base.isTorsionFree_ker_map_fundamentalGroup`: the torsion-freeness of this kernel,
  for `Γ` finite and preserving the base and `J`.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, Duke Math. J.
  171 (2022), Proposition 1.1.13.
-/

public section

open MulAction Representation Submodule

namespace RootPairing.Base

variable {ι M N Γ : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Group Γ] [Finite Γ]

/-- Let a finite group `Γ` act on a root datum, preserving the simple indices and a subset `J` of
them. Let `L` be the span of the coroots of `J`, and `f` the projection from `N ⧸ L` to
`N ⧸ ℤΦ^∨`. Then the kernel of the map induced by `f` on `Γ`-coinvariants is torsion-free. -/
theorem isTorsionFree_ker_map_fundamentalGroup (b : P.Base) (μ : Γ →* P.Aut) {J : Set ι}
    (hJ : J ⊆ b.support) (hμb : ∀ γ, Set.MapsTo (μ γ).indexEquiv b.support b.support)
    (hμJ : ∀ γ, Set.MapsTo (μ γ).indexEquiv J J)
    (L : Subrepresentation (P.dualGaloisRepresentation μ))
    (hL : L.toSubmodule = span ℤ (P.coroot '' J))
    (f : L.quotient.IntertwiningMap (P.fundamentalGroupRepresentation μ))
    (hf : ∀ x : N, f (Submodule.Quotient.mk x) = Submodule.Quotient.mk x) :
    Module.IsTorsionFree ℤ
      (LinearMap.ker (Coinvariants.map L.quotient (P.fundamentalGroupRepresentation μ) f)) := by
  let K : Subrepresentation L.quotient :=
    ⟨LinearMap.ker f.toLinearMap, fun γ x hx ↦ by
      rw [LinearMap.mem_ker, IntertwiningMap.toLinearMap_apply] at hx ⊢
      rw [IntertwiningMap.isIntertwining, hx, map_zero]⟩
  let : MulAction Γ ι :=
    { smul := fun γ i ↦ (μ γ).indexEquiv i
      one_smul := fun i ↦ by
        change (μ 1).indexEquiv i = i
        rw [map_one]
        rfl
      mul_smul := fun γ δ i ↦ by
        change (μ (γ * δ)).indexEquiv i = (μ γ).indexEquiv ((μ δ).indexEquiv i)
        rw [map_mul]
        rfl }
  let T : SubMulAction Γ ι :=
    { carrier := ↑b.support \ J
      smul_mem' := fun γ i hi ↦ ⟨hμb γ hi.1, fun h ↦ hi.2 <| by
        have h' : γ⁻¹ • γ • i ∈ J := hμJ γ⁻¹ h
        rwa [inv_smul_smul] at h'⟩ }
  have hmk : ∀ i : T, Submodule.Quotient.mk (P.coroot i) ∈ K.toSubmodule := fun i ↦ by
    change f (Submodule.Quotient.mk (P.coroot i)) = 0
    rw [hf, Submodule.Quotient.mk_eq_zero]
    exact subset_span (Set.mem_range_self _)
  let v : T → K.toSubmodule := fun i ↦ ⟨Submodule.Quotient.mk (P.coroot i), hmk i⟩
  have hli : LinearIndependent ℤ v := by
    have h : LinearIndepOn ℤ (mkQ (span ℤ (P.coroot '' J)) ∘ P.coroot) (↑b.support \ J) :=
      (LinearIndepOn.quotient_iff_union (b.linearIndepOn_coroot.mono hJ)
        Set.disjoint_sdiff_right).2 <| by
        rw [Set.union_diff_cancel hJ]
        exact b.linearIndepOn_coroot
    rw [← hL] at h
    exact LinearIndependent.of_comp K.toSubmodule.subtype h
  have hsp : ⊤ ≤ span ℤ (Set.range v) := by
    rintro ⟨y, hy⟩ -
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hx : x ∈ L.toSubmodule ⊔ span ℤ (P.coroot '' (↑b.support \ J)) := by
      rw [hL, ← span_union, ← Set.image_union, Set.union_diff_cancel hJ,
        b.span_int_coroot_support]
      change f (Submodule.Quotient.mk x) = 0 at hy
      rwa [hf, Submodule.Quotient.mk_eq_zero] at hy
    have hmap : Submodule.Quotient.mk x ∈
        (span ℤ (P.coroot '' (↑b.support \ J))).map L.toSubmodule.mkQ := by
      obtain ⟨l, hl, z, hz, rfl⟩ := mem_sup.1 hx
      refine ⟨z, hz, ?_⟩
      rw [mkQ_apply, Submodule.Quotient.eq]
      simpa using L.toSubmodule.neg_mem hl
    have hrange : (span ℤ (Set.range v)).map K.toSubmodule.subtype =
        (span ℤ (P.coroot '' (↑b.support \ J))).map L.toSubmodule.mkQ := by
      rw [map_span, map_span, ← Set.range_comp, Set.image_image, Set.image_eq_range]
      rfl
    rw [← hrange] at hmap
    obtain ⟨w, hw, hwx⟩ := hmap
    convert hw
    exact Subtype.ext hwx.symm
  let B := Module.Basis.mk hli hsp
  have hB : ∀ (γ : Γ) (i : T), K.toRepresentation γ (B i) = B (γ • i) := fun γ i ↦ by
    simp only [B, Module.Basis.mk_apply]
    refine Subtype.ext ?_
    change L.quotient γ (Submodule.Quotient.mk (P.coroot i)) =
      Submodule.Quotient.mk (P.coroot ((μ γ).indexEquiv i))
    rw [← P.dualGaloisRepresentation_coroot μ]
    rfl
  have := (Coinvariants.equivFinsuppOrbits K.toRepresentation B hB).injective.moduleIsTorsionFree
    _ fun r x ↦ map_smul _ r x
  exact Coinvariants.isTorsionFree_ker_map K.subtype f Subtype.val_injective
    (fun x ↦ ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩)
    (fun y ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact ⟨Submodule.Quotient.mk x, hf x⟩)
    (IsRegular.of_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne'))

end RootPairing.Base
