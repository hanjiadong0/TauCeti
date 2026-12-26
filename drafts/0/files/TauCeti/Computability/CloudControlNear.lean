/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Encoding

/-!
# Canonical binary numerals

Mathlib's encoding of natural numbers is little-endian. Zero is encoded by the empty string
and every other numeral ends in a one.
-/

public section

open Computability

namespace TauCeti.Computability

/-- A natural number's binary encoding has exactly its bit size, including length zero for zero. -/
@[simp]
theorem length_encodeNat_cloud (n : ℕ) : (encodeNat n).length = n.size := by
  conv_rhs => rw [← Num.to_of_nat n, ← Num.natSize_to_nat]
  unfold encodeNat
  cases (n : Num) with
  | zero => rfl
  | pos p =>
    simp only [encodeNum, Num.natSize]
    induction p <;> simp [encodePosNum, PosNum.natSize, *]

end TauCeti.Computability
