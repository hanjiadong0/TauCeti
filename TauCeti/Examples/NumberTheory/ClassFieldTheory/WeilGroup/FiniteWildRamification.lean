/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.WildCutoff
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Topology

/-!
# Unramified parameters have no wild ramification

Let `K` be a nonarchimedean local field with Weil group `W_K` and wild inertia `P_K`. A crossed
cocycle of `W_K` for an action through `η : W_K → Q` is unramified if it is trivial on inertia, and
`Q` is unramified if `η` is trivial on inertia. Then the wild cutoff of the cocycle in `P_K` is all
of `P_K`, so the cocycle lies in the piece of the parameters that are trivial on `P_K`. The same
holds for each subgroup `P` of `P_K`, so this piece lies in the piece of `P`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Remark VIII.1.2 and the proof of Theorem VIII.1.3.
-/

public section

open TauCeti.ClassFieldTheory

namespace TauCeti.Examples.UnramifiedParameter

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {H Q : Type*} [Group H] [Group Q] {β : Q →* MulAut H} {η : WeilGroup K →* Q}

/-- If `η` and the crossed cocycle `c` are trivial on inertia, the kernel of the degree, then the
wild cutoff of `c` in a subgroup `P` of wild inertia is `P`. The case of `P` equal to wild inertia
says that an unramified parameter has no wild ramification. -/
theorem wildCutoff_eq_self_of_le_wildInertia {c : CrossedCocycle (β.comp η)}
    (hη : (weilDegree K).ker ≤ η.ker) (hc : (weilDegree K).ker ≤ c.ker)
    {P : Subgroup (WeilGroup K)} (hP : P ≤ (wildInertiaSubgroup K).comap (weilToAbsolute K)) :
    c.wildCutoff P = P := by
  have h : P ≤ (weilDegree K).ker := by
    rw [ker_weilDegree]
    exact hP.trans (Subgroup.comap_mono (wildInertiaSubgroup_le_inertiaSubgroup K))
  exact CrossedCocycle.wildCutoff_le_left.antisymm
    (CrossedCocycle.le_wildCutoff_iff.2 ⟨le_inf le_rfl (h.trans hη), fun _ hx ↦
      CrossedCocycle.mem_ker.1 (hc (h hx))⟩)

end TauCeti.Examples.UnramifiedParameter
