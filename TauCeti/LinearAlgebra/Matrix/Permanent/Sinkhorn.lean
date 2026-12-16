/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import TauCeti.LinearAlgebra.Matrix.Permanent.Inequalities
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Permanent bounds from diagonal scaling

A Sinkhorn scaling multiplies rows and columns by positive factors to give row and column
sums equal to one. The free energy here is the sum of `w * log a - w * log w`, where `a`
is an original entry and `w` is the corresponding scaled entry.

## Main results

* `Matrix.permanent_le_one`: a permanent bound from unit column sums.
* `Matrix.free_energy_sub_log_permanent`: the gap in terms of the scaled permanent.
* `Matrix.log_permanent_le`: a logarithmic bound from unit column sums.
* `Matrix.log_permanent_eq_free_energy_iff`: the equality criterion.
* `Matrix.sinkhorn_value`: the free energy in terms of the scaling factors.
* `Matrix.log_abs_det_le_free_energy`: the determinant bound.
-/

public section

open scoped BigOperators

namespace Matrix

open Real

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A nonnegative square matrix with unit column sums has permanent at most one. -/
theorem permanent_le_one {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    (A : Matrix n n R) (hA : ∀ i j, 0 ≤ A i j) (hcol : ∀ j, ∑ i, A i j = 1) :
    A.permanent ≤ 1 := by
  simpa only [hcol, Finset.prod_const_one] using permanent_le_prod_colSum A hA

/-- The gap between the scaling expression and the log permanent is the negative log
of the scaled permanent. -/
theorem free_energy_sub_log_permanent (A : Matrix n n ℝ) (x y : n → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hper : 0 < A.permanent) :
    (-(∑ i, log (x i)) - ∑ i, log (y i)) - log A.permanent =
      -log (diagonal x * A * diagonal y).permanent := by
  have hX : 0 < ∏ i, x i := Finset.prod_pos (fun i _ => hx i)
  have hY : 0 < ∏ i, y i := Finset.prod_pos (fun i _ => hy i)
  rw [permanent_diagonal_mul_mul_diagonal, log_mul (mul_pos hX hY).ne' hper.ne',
    log_mul hX.ne' hY.ne', log_prod (fun i _ => (hx i).ne'),
    log_prod (fun i _ => (hy i).ne')]
  ring

/-- Positive diagonal factors that give unit column sums bound the log permanent. -/
theorem log_permanent_le (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j) (x y : n → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hcol : ∀ j, ∑ i, x i * A i j * y j = 1) (hper : 0 < A.permanent) :
    log A.permanent ≤ -(∑ i, log (x i)) - ∑ i, log (y i) := by
  have hW : (diagonal x * A * diagonal y).permanent ≤ 1 :=
    permanent_le_one _ (fun i j => by
      simpa only [mul_diagonal, diagonal_mul] using
        mul_nonneg (mul_nonneg (hx i).le (hA i j)) (hy j).le)
      (by simpa only [mul_diagonal, diagonal_mul] using hcol)
  have hw : 0 < (diagonal x * A * diagonal y).permanent := by
    rw [permanent_diagonal_mul_mul_diagonal]
    exact mul_pos
      (mul_pos (Finset.prod_pos (fun i _ => hx i)) (Finset.prod_pos (fun i _ => hy i))) hper
  have hlog := log_le_log hw hW
  rw [log_one] at hlog
  linarith only [hlog, free_energy_sub_log_permanent A x y hx hy hper]

/-- The log permanent equals the scaling expression exactly when the scaled permanent is one. -/
theorem log_permanent_eq_free_energy_iff (A : Matrix n n ℝ) (x y : n → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hper : 0 < A.permanent) :
    log A.permanent = -(∑ i, log (x i)) - ∑ i, log (y i) ↔
      (diagonal x * A * diagonal y).permanent = 1 := by
  have hgap := free_energy_sub_log_permanent A x y hx hy hper
  constructor
  · intro heq
    have hw : 0 < (diagonal x * A * diagonal y).permanent := by
      rw [permanent_diagonal_mul_mul_diagonal]
      exact mul_pos
        (mul_pos (Finset.prod_pos (fun i _ => hx i)) (Finset.prod_pos (fun i _ => hy i))) hper
    exact eq_one_of_pos_of_log_eq_zero hw (by linarith only [heq, hgap])
  · intro hone
    rw [hone, log_one] at hgap
    linarith only [hgap]

omit [DecidableEq n] in
/-- The free energy of a Sinkhorn scaling is the negative sum of the logs of its factors. -/
theorem sinkhorn_value (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j) (x y : n → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hrow : ∀ i, ∑ j, x i * A i j * y j = 1)
    (hcol : ∀ j, ∑ i, x i * A i j * y j = 1) :
    ∑ i, ∑ j, (x i * A i j * y j * log (A i j) + negMulLog (x i * A i j * y j)) =
      -(∑ i, log (x i)) - ∑ j, log (y j) := by
  have hterm : ∀ i j,
      x i * A i j * y j * log (A i j) + negMulLog (x i * A i j * y j) =
        -(x i * A i j * y j * log (x i)) - x i * A i j * y j * log (y j) := by
    intro i j
    rcases (hA i j).eq_or_lt with h | h
    · rw [← h]
      simp [negMulLog]
    · rw [negMulLog, log_mul (mul_pos (hx i) h).ne' (hy j).ne', log_mul (hx i).ne' h.ne']
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hX : ∑ i, ∑ j, x i * A i j * y j * log (x i) = ∑ i, log (x i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_mul, hrow i, one_mul]
  have hY : ∑ i, ∑ j, x i * A i j * y j * log (y j) = ∑ j, log (y j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_mul, hcol j, one_mul]
  rw [hX, hY]

/-- The free energy of a Sinkhorn scaling of the entrywise absolute values bounds
the log absolute determinant. -/
theorem log_abs_det_le_free_energy (V : Matrix n n ℝ) (hdet : V.det ≠ 0) (x y : n → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hrow : ∀ i, ∑ j, x i * |V i j| * y j = 1)
    (hcol : ∀ j, ∑ i, x i * |V i j| * y j = 1) :
    log |V.det| ≤
      ∑ i, ∑ j, (x i * |V i j| * y j * log |V i j| + negMulLog (x i * |V i j| * y j)) := by
  have hA : ∀ i j, 0 ≤ (V.map abs) i j := fun i j => abs_nonneg _
  have hdetpos : 0 < |V.det| := abs_pos.mpr hdet
  have hle := abs_det_le_permanent V
  have hper : 0 < (V.map abs).permanent := hdetpos.trans_le hle
  have hvalue := sinkhorn_value (V.map abs) hA x y hx hy hrow hcol
  simp only [map_apply] at hvalue
  rw [hvalue]
  exact (log_le_log hdetpos hle).trans (log_permanent_le (V.map abs) hA x y hx hy hcol hper)

end Matrix
