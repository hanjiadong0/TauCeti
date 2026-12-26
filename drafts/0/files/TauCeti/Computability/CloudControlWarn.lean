/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Encoding

/-!
# A control
-/

public section

namespace TauCeti.Computability

/-- A control. -/
theorem cloud_control_warn (n : ℕ) : n * n + n = n * (n + 1) := by
  have h : n = n := rfl
  ring

end TauCeti.Computability
