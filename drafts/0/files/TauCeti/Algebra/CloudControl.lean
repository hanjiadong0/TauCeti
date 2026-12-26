/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import Mathlib.Algebra.Group.Basic

/-!
# A control for the test
-/

public section

namespace TauCeti

/-- The left side is no simp normal form. -/
@[simp] theorem cloudControl (a b : Nat) : a * 1 + (b + 0) = a + b := by simp

end TauCeti
