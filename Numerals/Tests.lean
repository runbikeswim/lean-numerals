/-
Copyright (c) 2025, 2026 Dr. Stefan Kusterer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Stefan Kusterer
-/

import Numerals.Basic
import Numerals.Equiv
import Numerals.Orders
import Numerals.Add
import Numerals.Sub
import Numerals.Prune
import Numerals.DiscardTZ
import Numerals.OfNat
import Numerals.OfString

/-!
# Tests for Numerals

This file consolidates all `#eval` and `example` test cases from the various
module files. Run with `lake build` to execute all tests.
-/

set_option linter.all true

namespace Tests

/-! ## Basic Construction and toNat -/

section BasicConstruction

-- Zero and one in various bases
#eval (0 : TZNumeral base10)
#eval (1 : TZNumeral base10)
#eval (0 : Numeral base10)
#eval (1 : Numeral base10)

-- toNat conversions
#eval ((⟨[2, 1]⟩ : TZNumeral base10).toNat)  -- 12
#eval ((⟨[1, 1]⟩ : TZNumeral base2).toNat)   -- 3
#eval ((⟨[0, 0, 1]⟩ : TZNumeral base2).toNat) -- 4
#eval ((⟨[5, 1]⟩ : TZNumeral base8).toNat)   -- 13
#eval ((⟨[15, 14, 13, 12, 11, 10]⟩ : TZNumeral base16).toNat) -- 0xabcdef

-- ofNat round-trip
#eval ((TZNumeral.ofNat 123 : TZNumeral base10).toNat)
#eval ((TZNumeral.ofNat 0 : TZNumeral base10).toNat)
#eval ((Numeral.ofNat 42 : Numeral base10).toNat)

end BasicConstruction

/-! ## Equality and Equivalence -/

section EqualityEquiv

-- Decidable equality
#eval ((⟨[1, 2]⟩ : TZNumeral base10) = ⟨[1, 2]⟩)
#eval ((⟨[1, 2]⟩ : TZNumeral base10) = ⟨[2, 1]⟩)
#eval ((⟨[1, 2]⟩ : Numeral base10) = ⟨[1, 2]⟩)

-- Equivalence with trailing zeros
#eval ((⟨[1, 0]⟩ : TZNumeral base10) ≈ ⟨[1]⟩)
#eval ((⟨[0, 0]⟩ : TZNumeral base10) ≈ 0)
#eval ((⟨[1, 2, 0, 0]⟩ : TZNumeral base10) ≈ ⟨[1, 2]⟩)

-- Numeral: equivalence implies equality
#eval ((⟨[1, 2]⟩ : Numeral base10) ≈ ⟨[1, 2]⟩)

end EqualityEquiv

/-! ## Ordering -/

section Ordering

-- LE instances (decidable)
example : (⟨[]⟩ : TZNumeral base10) ≤ (⟨[]⟩ : TZNumeral base10) := by decide
example : (⟨[]⟩ : TZNumeral base10) ≤ (⟨[0]⟩ : TZNumeral base10) := by decide
example : (⟨[]⟩ : TZNumeral base10) ≤ (⟨[1]⟩ : TZNumeral base10) := by decide
example : (⟨[1]⟩ : TZNumeral base10) ≤ (⟨[1]⟩ : TZNumeral base10) := by decide
example : ¬ (⟨[1]⟩ : TZNumeral base10) ≤ (⟨[0]⟩ : TZNumeral base10) := by decide

-- LT instances
#eval ((⟨[1]⟩ : TZNumeral base10) < ⟨[2]⟩)
#eval ((⟨[2]⟩ : TZNumeral base10) < ⟨[1]⟩)
#eval ((⟨[]⟩ : TZNumeral base10) < ⟨[1]⟩)
#eval ¬ ((⟨[1]⟩ : TZNumeral base10) < ⟨[1]⟩)

-- Numeral ordering
#eval ((⟨[1]⟩ : Numeral base10) ≤ ⟨[2]⟩)
#eval ((⟨[2]⟩ : Numeral base10) ≤ ⟨[1]⟩)

-- toNat consistency
example {a b : TZNumeral base10} (h : a ≤ b) : a.toNat ≤ b.toNat :=
  TZNumeral.toNat_le_of_le h

end Ordering

/-! ## Addition -/

section Addition

-- Basic addition
#eval ((⟨[1]⟩ : TZNumeral base10) + ⟨[2]⟩)           -- 3
#eval ((⟨[5]⟩ : TZNumeral base10) + ⟨[5]⟩)           -- 10 (carry)
#eval ((⟨[9, 9]⟩ : TZNumeral base10) + ⟨[1]⟩)        -- 100 (multi-carry)
#eval ((⟨[1, 1]⟩ : TZNumeral base2) + ⟨[1]⟩)         -- 4 in binary

-- Addition commutativity
example {a b : TZNumeral base10} : a + b = b + a := TZNumeral.add_comm
example {a b : Numeral base10} : a + b = b + a := Numeral.add_comm

-- Addition with zero
#eval ((⟨[3, 2]⟩ : TZNumeral base10) + 0)
#eval (0 + (⟨[3, 2]⟩ : TZNumeral base10))

-- toNat distributes over addition
example {a b : TZNumeral base10} : (a + b).toNat = a.toNat + b.toNat :=
  TZNumeral.add_toNat_distrib

-- Numeral addition
#eval ((⟨[1]⟩ : Numeral base10) + ⟨[2]⟩)
#eval ((⟨[5]⟩ : Numeral base10) + ⟨[5]⟩)

end Addition

/-! ## Subtraction -/

section Subtraction

-- Basic subtraction (when a ≥ b)
#eval ((⟨[3]⟩ : TZNumeral base10) - ⟨[1]⟩)           -- 2
#eval ((⟨[0, 1]⟩ : TZNumeral base10) - ⟨[1]⟩)        -- 9 (borrow)
#eval ((⟨[5]⟩ : TZNumeral base10) - ⟨[5]⟩)           -- 0

-- Subtraction when a < b gives 0
#eval ((⟨[1]⟩ : TZNumeral base10) - ⟨[3]⟩)           -- 0
#eval ((0 : TZNumeral base10) - ⟨[5]⟩)               -- 0

-- Subtraction with zero
#eval ((⟨[3, 2]⟩ : TZNumeral base10) - 0)
#eval ((⟨[0]⟩ : TZNumeral base10) - 0)               -- trailing zero pruned

-- hSub.doDigits tests
#eval TZNumeral.hSub.doDigits base10 [1] [] 0
#eval TZNumeral.hSub.doDigits base10 [1] [0] 0
#eval TZNumeral.hSub.doDigits base10 [1] [0, 0, 0] 0
#eval TZNumeral.hSub.doDigits base10 [1] [1] 0
#eval TZNumeral.hSub.doDigits base10 [1] [1, 0] 0
#eval TZNumeral.hSub.doDigits base10 [1] [1, 0, 0] 0

end Subtraction

/-! ## Prune and DiscardTZ -/

section PruneDiscardTZ

-- Prune removes trailing zeros
#eval (TZNumeral.prune [1, 2, 0, 0] (base := base10))
#eval (TZNumeral.prune [0, 0, 0] (base := base10))
#eval (TZNumeral.prune [] (base := base10))

-- DiscardTZ
#eval (TZNumeral.discardTZ ⟨[1, 2, 0, 0]⟩ (base := base10))
#eval (TZNumeral.discardTZ ⟨[0, 0]⟩ (base := base10))

end PruneDiscardTZ

/-! ## String Parsing and Printing -/

section StringParsing

-- ToString
#eval s!"{(⟨[1, 2, 3]⟩ : TZNumeral base10)}"       -- "321"
#eval s!"{(⟨[1, 1]⟩ : TZNumeral base2)}"            -- "0b11"
#eval s!"{(⟨[5, 1]⟩ : TZNumeral base8)}"            -- "0o15"
#eval s!"{(⟨[10, 11]⟩ : TZNumeral base16)}"          -- "0xba"

-- Parsing
#eval (((Numeral.parse "0b11000000" base2).snd).val!).toNat
#eval (((Numeral.parse "123" base10).snd).val!).toNat
#eval (((Numeral.parse "0o700" base8).snd).val!).toNat
#eval (((Numeral.parse "0xaffe" base16).snd).val!).toNat

-- Base 60 parsing
def base60 : NatGtOne := ⟨60, by decide⟩
#eval (Numeral.parseBase "(60)1,45").snd
#eval (Numeral.parseDecimalNumberSeq "1,45" base60)
#eval (((Numeral.parse "(60)23,59" base60).snd).val!).toNat

end StringParsing

/-! ## OfNat -/

section OfNatTests

-- OfNat for various values
#eval (0 : TZNumeral base10)
#eval (1 : TZNumeral base10)
#eval (42 : TZNumeral base10)
#eval (255 : TZNumeral base16)

-- ofNat_toNat_cancel
example (n : Nat) : (TZNumeral.ofNat n (base := base10)).toNat = n :=
  TZNumeral.toNat_ofNat_cancel n

example (n : Numeral base10) : Numeral.ofNat n.toNat = n :=
  Numeral.ofNat_toNat_cancel n

end OfNatTests

end Tests
