/-
Copyright (c) 2025, 2026 Dr. Stefan Kusterer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Stefan Kusterer
-/

import Numerals.Extra

/-!
# Numerals.Basic

`Numeral.Basic` provides two types for the representation of natural numbers in a
[positional numeral system](https://en.wikipedia.org/wiki/List_of_numeral_systems#Standard_positional_numeral_systems)
for an arbitrary basis (i.e. any natural number larger than one):
* `TZNumeral` for which _trailing_ zeros (having the same effect as _leading_ zeros in regular numerals due to the inverted
  order in which digits are stored) are permitted, which means that there are multiple equivalent representations
  of the same natural number and
* `Numeral`, which is a subtype of `TZNumeral` but without ambiguity in the representation, which is achieved by excluding
  trailing zeros.

In particular, it provides non-primitive functions for basic operations such as addition and subtraction
of numerals and theorems that ensure that these functions are consistent with the respective operations on
[`Nat`](https://lean-lang.org/doc/reference/latest/Basic-Types/Natural-Numbers/#Nat).
This is useful for proofing theorems that refer to the representation of natural numbers as
numerals in positional notation.

-/

set_option linter.all true

section NatGtOne

/--
`NatGtOne` is the type of natural numbers greater than one, used as bases for
positional numeral systems. A base must be at least 2 for a positional system
to be meaningful.
-/
def NatGtOne := { n : Nat // 1 < n } deriving DecidableEq

/-- The base 2 (binary). -/
abbrev base2 : NatGtOne := ⟨2, by decide⟩

/-- The base 8 (octal). -/
abbrev base8 : NatGtOne := ⟨8, by decide⟩

/-- The base 10 (decimal). -/
abbrev base10 : NatGtOne := ⟨10, by decide⟩

/-- The base 16 (hexadecimal). -/
abbrev base16 : NatGtOne := ⟨16, by decide⟩

/--
`FinBase base` is the type of digits valid for `base`, i.e. natural numbers
less than `base.val`. This is an abbreviation for `Fin base.val`.
-/
abbrev FinBase (base : NatGtOne) : Type := Fin base.val

namespace NatGtOne

/--
`Fin base` is the type of digits valid for `base`, i.e. natural numbers
less than `base.val`. This is an abbreviation for `FinBase base`.
-/
abbrev Fin (base : NatGtOne) : Type := FinBase base

theorem val_pos {base : NatGtOne} : 0 < base.val :=
  (Nat.lt_trans (by decide)) base.property

theorem val_ne_zero {base : NatGtOne} : base.val ≠ 0 :=
  Nat.ne_zero_of_lt base.val_pos

/--
`zero base` is the digit `0` as an element of `base.Fin`.
-/
def zero (base : NatGtOne) : base.Fin := ⟨0, base.val_pos⟩

theorem zero_coe_eq {base : NatGtOne} : (base.zero : Nat) = 0 := rfl

/--
`one base` is the digit `1` as an element of `base.Fin`.
-/
def one (base : NatGtOne) : base.Fin := ⟨1, base.property⟩

instance instNeZeroNatGtOne (base : NatGtOne) : NeZero base.val := ⟨base.val_ne_zero⟩

end NatGtOne

namespace Fin

theorem eq_zero_of_le_zero {base : NatGtOne} {a : base.Fin} (h : a ≤ base.zero) :
  a = base.zero := Fin.le_antisymm h (Fin.zero_le a)

theorem le_zero_iff' {base : NatGtOne} {y : base.Fin} : y ≤ 0 ↔ y = 0 :=
  Iff.intro Fin.eq_zero_of_le_zero (fun h => by rw [h]; exact Fin.le_refl 0)

theorem toNat_zero_eq_zero {base : NatGtOne} : Fin.toNat base.zero = 0 := rfl

end Fin

namespace FinBase

instance coeToNat (base : NatGtOne) : CoeOut base.Fin Nat := ⟨Fin.toNat⟩

/--
`ne_zero_imp_coe_ne_zero α β` is the proposition that for all `a : α`,
if `a ≠ 0` then `(a : β) ≠ 0`. This expresses that the coercion from `α` to `β`
preserves non-zero-ness.
-/
abbrev ne_zero_imp_coe_ne_zero (α β : Type) [CoeOut α β] [Zero α] [Zero β] : Prop :=
  ∀ a : α , a ≠ 0 → (a : β) ≠ 0

theorem ne_zero_imp_coeToNat_ne_zero {base : NatGtOne} : ne_zero_imp_coe_ne_zero base.Fin Nat := by
  intro h1 h2
  simp only [ne_eq, CoeOut.coe, Fin.toNat, Fin.val_eq_zero_iff] at ⊢ h2
  assumption

theorem eq_iff_eq_val {base : NatGtOne} {a b : base.Fin} : a = b ↔ a.val = b.val := by
  constructor
  · intro h
    rw [h]
  · intro h
    ext
    assumption

theorem zero_eq_zero {base : NatGtOne} : base.zero = ⟨0, base.val_pos⟩ := rfl

theorem one_eq_one {base : NatGtOne} : base.one = ⟨1, base.property⟩ := rfl

theorem zero_ne_one {base : NatGtOne} : base.zero ≠ base.one := by
  simp only [ne_eq, zero_eq_zero, one_eq_one]
  intro h
  simp only [eq_iff_eq_val] at h
  contradiction

theorem one_ne_zero {base : NatGtOne} : base.one ≠ base.zero := Ne.symm zero_ne_one

/--
returns an element of type `base.Fin` with a value of `n` modulo `base.val` (with `n` being the natural
number provided as input). This is identical to what `CoeOut`
-/
def ofNat {base : NatGtOne} (n : Nat) : base.Fin := ⟨n % base.val, Nat.mod_lt n base.val_pos⟩

instance coeOfNat (base : NatGtOne) : Coe Nat base.Fin := ⟨ofNat⟩

theorem coeToNat_coeOfNat_eq_mod {base : NatGtOne} {n : Nat} :
  ((n : base.Fin) : Nat) = n % base.val := rfl

theorem coeToNat_ofNat_eq_mod {base : NatGtOne} {n : Nat} :
  CoeOut.coe (@ofNat base n) = n % base.val:= rfl

theorem ofNat_toNat_eq_mod {base : NatGtOne} (n : Nat) :
  (@ofNat base n).toNat = n % base.val := by
    simp only [Fin.toNat]
    exact coeToNat_ofNat_eq_mod

theorem ofNat_toNat_eq_of_lt {base : NatGtOne} {n : Nat} (h : n < base.val) :
  (@ofNat base n).toNat = n := by
    rw [@ofNat_toNat_eq_mod base n, Nat.mod_eq_of_lt h]

theorem ofNat_coe_cancel {base : NatGtOne} {x : base.Fin} : ofNat ↑x = x :=
  Fin.ofNat_val_eq_self x

instance instOfNat (base : NatGtOne) (n : Nat) : OfNat (base.Fin) n := ⟨ofNat n⟩
instance instCoeNat (base : NatGtOne) : Coe Nat (base.Fin) := ⟨ofNat⟩

theorem ofNat_mod_eq {base : NatGtOne} (n : Nat) :
  @ofNat base (n % base.val) = ofNat n := by
    simp only [ofNat, Nat.mod_mod]

theorem eq_zero_iff_eq_zero {base : NatGtOne} (x : base.Fin) : x = 0 ↔ x = @ofNat base 0 := by
  simp only [OfNat.ofNat, ofNat, (Nat.mod_eq_iff_lt base.val_ne_zero).mpr base.val_pos]

theorem ofNat_ne_zero_of_div_zero_of_ne {base : NatGtOne} {n : Nat} (h1 : n / base.val = 0) (h2 : n ≠ 0) :
  @ofNat base n ≠ 0 := by
  unfold ofNat
  have : n % base.val ≠ 0 := Nat.mod_ne_zero_of_one_lt_of_div_zero_of_ne base.property h1 h2
  intro h
  simp only [eq_iff_eq_val] at h
  contradiction

theorem ofNat_eq_zero_iff_mod_eq_zero {base : NatGtOne} (n : Nat) :
  @ofNat base n = 0 ↔ n % base.val = 0 := Fin.mk_eq_zero

theorem eq_one_iff_eq_one {base : NatGtOne} (x : base.Fin) : x = base.one ↔ x = @ofNat base 1 := by
  simp only [FinBase.one_eq_one, OfNat.ofNat, ofNat, (Nat.mod_eq_iff_lt base.val_ne_zero).mpr base.property]

instance instZero (base : NatGtOne) : Zero base.Fin := ⟨base.zero⟩

end FinBase

end NatGtOne

section List

namespace List

/--
`mapCoe` maps a coercion over a list, converting `List α` to `List β`
when a `CoeOut α β` instance is available.
-/
def mapCoe {α β : Type} [CoeOut α β] (l : List α) : List β := l.map (CoeOut.coe ·)

theorem nil_mapCoe_eq_nil {α β : Type} [CoeOut α β] :
  ([] : List α).mapCoe = ([] : List β) := rfl

theorem mapCoe_eq_nil_iff {α β : Type} [CoeOut α β] (l : List α) :
  l.mapCoe = ([] : List β) ↔ l = [] := by
  simp only [mapCoe, map_eq_nil_iff]

theorem cons_mapCoe_eq_cons_coe_mapCoe {α β : Type} [CoeOut α β] {x : α} {xs : List α} :
  (x :: xs).mapCoe = (x : β) :: xs.mapCoe := rfl

instance instCoeOut (α β : Type) [CoeOut α β] : CoeOut (List α) (List β) := ⟨mapCoe⟩

theorem nil_coe_eq_nil {α β : Type} [CoeOut α β] : ([] : List α) = ([] : List β) := rfl

theorem singleton_coe_eq_coe_singleton {α β : Type} [CoeOut α β] {a : α} : ([a] : List β) = [(a : β)] := rfl

theorem cons_coe_eq_coe_cons_coe {α β : Type} [CoeOut α β]  {a : α} {as : List α} :
  ((a::as) : List β)  = (a : β) :: (as : List β) := rfl

theorem coe_coe_eq_coe {α β : Type} [CoeOut α β]  {a : α} : ((a : β) : β) = (a : β) := rfl

theorem mapCoe_mapCoe_eq_mapCoe {α β : Type} [ca : CoeOut α β] [cb : CoeOut β β] {hcb : cb = ⟨id⟩} {a : List α}  :
  @(@a.mapCoe α β ca).mapCoe β β cb = (@a.mapCoe α β ca) := by
    rw [List.mapCoe.eq_def, CoeOut.coe.eq_def, hcb]
    simp only [id_eq, map_id_fun']

/--
`toListNat` converts a list of digits (`List base.Fin`) to a list of
natural numbers (`List Nat`) by coercing each digit to its underlying `Nat` value.
-/
def toListNat {base : NatGtOne} (l : List base.Fin) : List Nat := (l : List Nat)

theorem toListNat_nil_eq {base : NatGtOne} : @toListNat base [] = [] := nil_coe_eq_nil

theorem toListNat_singleton_eq {base : NatGtOne} {a : Fin base.val} :
  @toListNat base [a] = [↑a] := singleton_coe_eq_coe_singleton

theorem cons_toListNat_eq {base : NatGtOne} {a : Fin base.val} {as : List base.Fin} :
  (a::as).toListNat = ↑a :: as.toListNat := cons_coe_eq_coe_cons_coe

/--
`noTrailingZero l` is the proposition that list `l` has no trailing zeros.
Since digits are stored in little-endian order (least significant digit first),
a "trailing zero" in the list corresponds to a "leading zero" in the
conventional big-endian representation. For an empty list, this is vacuously true.
-/
def noTrailingZero {α : Type} [Zero α] [DecidableEq α] (l : List α) : Prop :=
 (h : l ≠ []) → l.getLast h ≠ 0

theorem nil_noTrailingZero {α : Type} [Zero α] [DecidableEq α] : ([] : List α).noTrailingZero := by
  unfold noTrailingZero; intro; contradiction

theorem noTrailingZero_of {α : Type} [Zero α] [DecidableEq α] {l : List α}
  (h1 : l ≠ []) (h2 : l.getLast h1 ≠ 0) : l.noTrailingZero := by
  unfold noTrailingZero
  intro
  exact h2

theorem not_noTrailingZero_of {α : Type} [Zero α] [DecidableEq α] {l : List α}
  (h1 : l ≠ []) (h2 : l.getLast h1 = 0) : ¬ l.noTrailingZero := by
  unfold noTrailingZero
  intro h3
  exact absurd h2 (h3 h1)

theorem singleton_noTrailingZero_of_ne_zero {α : Type} [Zero α] [DecidableEq α] {a : α} (h : a ≠ 0) :
  [a].noTrailingZero := by
  unfold noTrailingZero
  intro
  simp only [List.getLast_singleton]
  assumption

theorem ne_zero_of_singleton_noTrailingZero {α : Type} [Zero α] [DecidableEq α] {a : α} (h : [a].noTrailingZero) :
  a ≠ 0 := by
  unfold noTrailingZero at h
  exact h (cons_ne_nil a [])

theorem not_singleton_noTrailingZero_of_eq_zero {α : Type} [Zero α] [DecidableEq α] {a : α} (h : a = 0) :
  ¬ [a].noTrailingZero := by
  unfold noTrailingZero
  intro h1
  simp only [List.getLast_singleton] at h1
  exact absurd h (h1 (cons_ne_nil a []))

theorem eq_zero_of_not_singleton_noTrailingZero {α : Type} [Zero α] [DecidableEq α] {a : α} (h : ¬ [a].noTrailingZero) :
  a = 0 := by
  unfold noTrailingZero at h
  simp only [getLast_singleton, ne_eq, cons_ne_self, not_false_eq_true] at h
  simp only [forall_const, Decidable.not_not] at h
  assumption

theorem cons_noTrailingZero_of {α : Type} [Zero α] [DecidableEq α] {a : α} {l : List α}
  (h : l.noTrailingZero ∧ (l = [] → a ≠ 0)) : (a::l).noTrailingZero := by
  unfold noTrailingZero at h
  match l with
  | [] => exact singleton_noTrailingZero_of_ne_zero (h.right rfl)
  | x::xs =>
    unfold noTrailingZero
    intro h1
    rw [getLast_cons_cons]
    exact h.left (cons_ne_nil x xs)

theorem tail_noTrailingZero_and_of {α : Type} [Zero α] [DecidableEq α] {a : α} {l : List α}
  (h : (a::l).noTrailingZero) : l.noTrailingZero ∧ (l = [] → a ≠ 0) := by
  match l with
  | [] => exact And.intro nil_noTrailingZero (fun _ ↦ ne_zero_of_singleton_noTrailingZero h)
  | x::xs =>
    unfold noTrailingZero at ⊢ h
    simp only [getLast_cons_cons] at h
    exact And.intro (fun t : x :: xs ≠ [] ↦ (h (cons_ne_nil a _))) (fun t : x :: xs = [] ↦ absurd t (cons_ne_nil x xs))

theorem cons_noTrailingZero_iff_noTrailingZero_and {α : Type} [Zero α] [DecidableEq α] {x : α} {xs : List α} :
  (x::xs).noTrailingZero ↔ xs.noTrailingZero ∧ (xs = [] → x ≠ 0) := by
  constructor
  · intro h
    exact tail_noTrailingZero_and_of h
  · intro h
    exact cons_noTrailingZero_of h

theorem noTrailingZero_imp_coe_noTrailingZero_of {α β : Type} [CoeOut α β]
  [Zero α] [Zero β] [DecidableEq α] [DecidableEq β] (h : FinBase.ne_zero_imp_coe_ne_zero α β) (l : List α) :
  l.noTrailingZero → (l : List β).noTrailingZero := by
  induction l with
  | nil => intro h; simp only [nil_mapCoe_eq_nil, nil_noTrailingZero]
  | cons x xs ih =>
    intro h1
    have h2 : xs.mapCoe = ([] : List β) → xs = [] := (mapCoe_eq_nil_iff xs).mp
    simp only [cons_mapCoe_eq_cons_coe_mapCoe]
    simp only [cons_noTrailingZero_iff_noTrailingZero_and] at ⊢ h1
    exact And.intro (ih h1.left) (fun t ↦ (h x) (h1.right (h2 t)))

theorem noTrailingZero_imp_toListNat_noTrailingZero {base : NatGtOne} (l : List base.Fin) :
  l.noTrailingZero → l.toListNat.noTrailingZero :=
  noTrailingZero_imp_coe_noTrailingZero_of FinBase.ne_zero_imp_coeToNat_ne_zero l

/--
`decNoTrailingZero l` decides whether list `l` has no trailing zeros.
-/
def decNoTrailingZero {α : Type} [Zero α] [DecidableEq α] (l : List α) : Decidable (l.noTrailingZero) :=
  match l with
  | [] => isTrue (by intro h; contradiction)
  | x::xs =>
    if g : (x::xs).getLast (cons_ne_nil x xs) ≠ 0 then
      isTrue (fun _ ↦ g)
    else
      isFalse (by
        simp only [noTrailingZero]
        simp only [Ne, Classical.not_not] at g
        intro h
        exact absurd g (h (cons_ne_nil x xs))
      )

instance instdDecNoTrailingZero (α : Type) [Zero α] [DecidableEq α] (l : List α) : Decidable (l.noTrailingZero) :=
  l.decNoTrailingZero

/--
`toNat l base` converts a list of digits (in little-endian order) to the
natural number it represents in the given base. The list is interpreted as
digits of a positional numeral system where the head of the list is the
least significant digit.
-/
def toNat {α : Type} [CoeOut α Nat] (l : List α) (base : NatGtOne) : Nat :=
  doDigits l.mapCoe base 1 0 where
    doDigits (a : List Nat) (base : NatGtOne) (factor acc : Nat) : Nat  :=
      match a with
      | [] => acc
      | x::xs => doDigits xs base (factor * base.val) (x * factor + acc)

/-
required for enabling `List.toNat` also to be applied to arguments of type `List Nat`
-/
instance instCoeOutNatNat : CoeOut Nat Nat := ⟨id⟩

theorem toNat_do_digits_nil {α : Type} [CoeOut α Nat] {base : NatGtOne} {factor acc : Nat} :
  toNat.doDigits ([] : List α) base factor acc = acc := rfl

theorem toNat_nil_eq {α : Type} [CoeOut α Nat] {base : NatGtOne}  :
  ([] : List α).toNat base = 0 := rfl

theorem toNat_do_digits_eq {α : Type} [CoeOut α Nat] {l : List α} {base : NatGtOne} {factor acc : Nat} :
  toNat.doDigits l base factor acc = acc + factor * (toNat.doDigits l base 1 0) := by
  induction l generalizing factor acc with
  | nil => simp_all only [toNat_do_digits_nil, Nat.mul_zero, Nat.add_zero]
  | cons head tail ih =>
    unfold toNat.doDigits
    simp only [Nat.one_mul, Nat.mul_one, Nat.add_zero]
    split
    · contradiction
    · rename_i l x xs hl
      simp only [cons_mapCoe_eq_cons_coe_mapCoe] at hl
      have : tail.mapCoe = xs := (List.cons_eq_cons.mp hl).right
      rw [← this, ih]
      rw (occs := .pos [2]) [ih]
      calc x * factor + acc + factor * base.val * toNat.doDigits tail.mapCoe base 1 0
          = acc + x * factor + factor * base.val * toNat.doDigits tail.mapCoe base 1 0 := by
            rw [Nat.add_comm (x * factor) acc]
        _ = acc + factor * x + factor * base.val * toNat.doDigits tail.mapCoe base 1 0 := by
            rw [Nat.mul_comm x factor]
        _ = acc + factor * x + factor * (base.val * toNat.doDigits tail.mapCoe base 1 0) := by
            rw [Nat.mul_assoc]
        _ = acc + (factor * x + factor * (base.val * toNat.doDigits tail.mapCoe base 1 0)) := by
            rw [Nat.add_assoc]
        _ = acc + factor * (x + base.val * toNat.doDigits tail.mapCoe base 1 0) := by
            rw [← Nat.left_distrib factor x (base.val * toNat.doDigits tail.mapCoe base 1 0)]

theorem toNat_do_digits_cons_eq {α : Type} [CoeOut α Nat] {x : α} {xs : List α} {base : NatGtOne} :
  toNat.doDigits (x::xs) base 1 0 = x + base.val * (toNat.doDigits xs base 1 0) := by
  simp only [toNat.doDigits, Nat.one_mul, Nat.add_zero, Nat.mul_one]
  exact toNat_do_digits_eq

theorem cons_toNat_eq {α : Type} [CoeOut α Nat] {x : α} {xs : List α} {base : NatGtOne} :
  (x::xs).toNat base = x + base.val * xs.toNat base := toNat_do_digits_cons_eq

theorem toListNat_toNat_eq_toNat {base : NatGtOne} {l : List base.Fin} : l.toListNat.toNat base = l.toNat base := by
  simp only [toListNat, toNat]
  rw [mapCoe_mapCoe_eq_mapCoe]
  simp only [instCoeOutNatNat]

theorem add_cons_toNat_eq {base : NatGtOne} {x : base.Fin} {xs : List base.Fin} {n : Nat} (h : x.val + n < base.val) :
  (⟨x.val + n, h⟩ :: xs).toNat base = n + (x :: xs).toNat base  := by
  calc (⟨x.val + n, h⟩ :: xs).toNat base = x.val + n + base.val * xs.toNat base := cons_toNat_eq
    _ = n + x.val + base.val * xs.toNat base := by rw [Nat.add_comm x.val n]
    _ = n + (x.val + base.val * xs.toNat base) := by rw [Nat.add_assoc n x.val (base.val * xs.toNat base)]
    _ = n + (x :: xs).toNat base := by simp [cons_toNat_eq, Fin.toNat_eq_val, CoeOut.coe]

end List
end List

section NumeralsThatCanHaveTrailingZeros

/--
`TZNumeral` provides a representation of a natural number in positional notation for `base`, with `digits`
in _reverse_ (little-endian) order. `base` can be any natural number larger than one.

`TZNumeral`s can have leading zeros as in
```
def p : TZNumeral ⟨10, by decide⟩ := ⟨[2, 1, 0]⟩
```
which represents the number `12` in base ten.
-/
@[ext]
structure TZNumeral (base : NatGtOne) where
  /-- The list of digits in little-endian order (least significant digit first). -/
  digits : List base.Fin
  deriving Repr

instance instCoe (base : NatGtOne) : Coe (List base.Fin) (TZNumeral base) where
  coe := fun l : List base.Fin ↦ {digits := l}

/--

Example:
```
def p : TZNumeral10 := [1, 2, 3, 0].toTZNumeral
#eval p -- { digits := [1, 2, 3, 0]}
```
-/
def List.toTZNumeral {base: NatGtOne} (a: List Nat) : TZNumeral base where
  digits := a.map (fun e : Nat => FinBase.ofNat e)

namespace TZNumeral

section Base
/--
returns the base of the provided `TZNumeral`

Example:
```
def p : TZNumeral10 := [1, 2, 3, 0].toTZNumeral
#eval p.base -- 10
```
-/
def base {_base : NatGtOne} (_ : TZNumeral _base) : NatGtOne := _base

end Base

section ToString

/--
`toString.doDigits base digits` converts a list of digits to a list of their
string representations. For base 16, digits 10-15 are rendered as "a"-"f".
For other bases, digits are rendered as decimal numbers.
-/
def toString.doDigits (base : NatGtOne) (digits : List base.Fin) : List String :=
    match digits with
    | [] => []
    | x::xs => (doDigit x.val base.val x.isLt)::(doDigits base xs)
    where doDigit (digit base : Nat) (h : digit < base) : String :=
      if g : base = 16 ∧ 10 ≤ digit then
        /- needed for avoiding "Missing cases"-error in the following match -/
        have : decide (digit < 16) := by
          rw [g.left] at h
          simp only [h, decide_true]
        match digit with
        | 10 => "a"
        | 11 => "b"
        | 12 => "c"
        | 13 => "d"
        | 14 => "e"
        | 15 => "f"
      else
        s!"{digit}"

/--
`toString n` renders a `TZNumeral` as a string. The output format depends on the base:
- Base 2: prefixed with `0b` (e.g., `0b101`)
- Base 8: prefixed with `0o` (e.g., `0o17`)
- Base 10: no prefix (e.g., `123`)
- Base 16: prefixed with `0x` (e.g., `0x1a2b`)
- Other bases: enclosed in parentheses with comma-separated decimal digits (e.g., `(60)1,45`)
-/
def toString {base : NatGtOne} (n : TZNumeral base) : String :=
  let s := toString.doDigits base n.digits
  let r := if s = [] then ["0"] else s.reverse
  match base.val with
  | 2 => s!"0b{String.join r}"
  | 8 => s!"0o{String.join r}"
  | 10 => s!"{String.join r}"
  | 16 => s!"0x{String.join r}"
  | _ => s!"({base.val}){",".intercalate r}"

instance {base : NatGtOne} : ToString (TZNumeral base) := ⟨toString⟩

end ToString

section Zero

/--
`zero` is the `TZNumeral` representing zero, with an empty digit list.
-/
abbrev zero {base : NatGtOne} : TZNumeral base := ⟨[]⟩

/--
`zero` is the default `TZNumeral` - for any base
-/
instance instInhabited (base : NatGtOne) : Inhabited (TZNumeral base) := ⟨zero⟩

theorem zero_eq_default {base : NatGtOne} : @zero base = default := rfl

/--
use `0` for zero

Example:
```
#eval (0 : TZNumeral10) -- { digits := [] }
```
-/
instance instZero (base : NatGtOne) : Zero (TZNumeral base) := ⟨zero⟩

theorem zero_eq_zero {base : NatGtOne} : @zero base = 0 := rfl

theorem digits_zero_eq_nil  {base : NatGtOne} : digits 0 = ([] : List base.Fin) := rfl

end Zero

section One

/--
`one` is the `TZNumeral` representing one, with a single digit `1`.
-/
abbrev one {base : NatGtOne} : TZNumeral base where
  digits := [base.one]

/--
use `1` for one

Example:
```
#eval (1 : TZNumeral10) -- { digits := [1] }
```
-/
instance instOne (base : NatGtOne) : One (TZNumeral base) where
  one := one

theorem one_eq_one {base : NatGtOne} : one = (⟨[⟨1, base.property⟩]⟩ : TZNumeral base) := rfl
theorem one_eq_one' {base : NatGtOne} : one = (1 : TZNumeral base) := rfl

theorem digits_one_eq_singleton_one {base : NatGtOne} : digits 1 = [base.one] := rfl

end One

section Equality

/--
asserts that two `TZNumeral`s are equal iff their lists of digits are equal
-/
theorem eq_iff_digits_eq {base : NatGtOne} (a b : TZNumeral base) :
  a = b ↔ a.digits = b.digits := by
  constructor
  · intro h
    simp only [h]
  · intro h
    ext
    simp only [h]

theorem ne_iff_digits_ne {base : NatGtOne} (a b : TZNumeral base) :
  a ≠ b ↔ a.digits ≠ b.digits := Classical.iff_iff_not_iff_not.mp (eq_iff_digits_eq a b)

theorem eq_zero_of_digits_eq_nil {base : NatGtOne} (a : TZNumeral base) (h : a.digits = []) : a = 0 := by
  simp only [eq_iff_digits_eq, OfNat.ofNat, Zero.zero]; assumption

/--
decidable equality
-/
def decEq {base : NatGtOne} (a b : TZNumeral base) : Decidable (a = b) :=
  if g : a.digits = b.digits then
    isTrue ((eq_iff_digits_eq a b).mpr g)
  else
    isFalse ((ne_iff_digits_ne a b).mpr g)

instance instDecidableEq (base : NatGtOne) (a b : TZNumeral base) : Decidable (a = b) :=
  decEq a b

end Equality

section Length

/--
provides the number of digits used by the given `TZNumeral`
-/
def length {base : NatGtOne} (n : TZNumeral base) : Nat := n.digits.length

end Length

section Cons

/--
puts `x` as additional digit in front of the digits of `y`
-/
def cons {base : NatGtOne} (x : Fin base.val) (y : TZNumeral base) : TZNumeral base where
  digits := List.cons x (y.digits)

theorem cons_zero_eq {base : NatGtOne} (x : Fin base.val) : cons x 0 = ⟨[x]⟩ := rfl

theorem cons_ne_zero {base : NatGtOne} (x : Fin base.val) (y : TZNumeral base) :
  cons x y ≠ 0 := by
  intro h1
  rw [eq_iff_digits_eq, digits_zero_eq_nil] at h1
  have h2 : (cons x y).digits = x :: y.digits := by simp only [cons]
  have h3 : (cons x y).digits ≠ [] := by rw [h2]; exact List.cons_ne_nil x y.digits
  exact absurd h1 h3

/--
`uncons a h` decomposes a non-zero `TZNumeral` into its least significant digit
and the remaining digits. The proof `h` that `a ≠ 0` is required to ensure the
digit list is non-empty.
-/
def uncons {base : NatGtOne} (a : TZNumeral base) (h : a ≠ 0) : base.Fin × (TZNumeral base) :=
  match g : a.digits with
  | [] => absurd (eq_zero_of_digits_eq_nil a g) h
  | x::xs => (x, ⟨xs⟩)

theorem uncons_cons_cancel {base : NatGtOne} (x : Fin base.val) (y : TZNumeral base) :
  uncons (cons x y) (cons_ne_zero x y) = (x,y) := by
  simp only [uncons, cons]

end Cons

section ToListNat

/--
`toListNat n` returns the digits of `n` as a list of natural numbers,
in little-endian order (least significant digit first).
-/
abbrev toListNat {base : NatGtOne} (n : TZNumeral base) : List Nat :=  n.digits.toListNat

theorem zero_toList_eq_nil {base : NatGtOne} : (@zero base).toListNat = [] := by
  simp only [toListNat, List.toListNat_nil_eq]

theorem toList_singleton_eq {base : NatGtOne} {a : Fin base.val} :
  @toListNat base ⟨[a]⟩ = [↑a] := by
  simp only [toListNat, List.toListNat_singleton_eq]

theorem cons_toList_eq_coe_cons_toList {base : NatGtOne} {a : Fin base.val} {as : TZNumeral base} :
  (cons a as).toListNat = ↑ a :: as.toListNat := by
  simp only [cons, toListNat, List.cons_toListNat_eq]

end ToListNat

section toNat

/--
`toNat n` converts a `TZNumeral` to the natural number it represents.
-/
def toNat {base : NatGtOne} (n : TZNumeral base) : Nat := n.digits.toNat base

theorem toNat_zero_eq_zero {base : NatGtOne} : (@zero base).toNat = 0 := rfl

theorem toNat_cons_eq {base : NatGtOne} {x : base.Fin} {xs : TZNumeral base}  :
  (cons x xs).toNat = x + base.val * xs.toNat := by
  simp only [toNat, cons, toNat]
  exact List.toNat_do_digits_cons_eq

end toNat

section NoTrailingZero

/--
`noTrailingZero n` is the proposition that the `TZNumeral` `n` has no trailing zeros
in its digit list (i.e., no leading zeros in the conventional big-endian representation).
-/
def noTrailingZero {base : NatGtOne} (n : TZNumeral base) : Prop :=
  n.digits.noTrailingZero

theorem zero_noTrailingZero {base : NatGtOne} : (@zero base).noTrailingZero := by
  simp only [noTrailingZero, List.nil_noTrailingZero]

theorem noTrailingZero_of_digits_eq_nil {base : NatGtOne} {n : TZNumeral base} (h : n.digits = []) :
  n.noTrailingZero := by
    simp only [noTrailingZero, h]
    exact List.nil_noTrailingZero

theorem noTrailingZero_of {base : NatGtOne} {n : TZNumeral base}
  (h1 : n.digits ≠ []) (h2 : n.digits.getLast h1 ≠ 0) :
  n.noTrailingZero := List.noTrailingZero_of h1 h2

theorem noTrailingZero_singleton_of {base : NatGtOne} {n : base.Fin} (h : n ≠ 0) :
  noTrailingZero ⟨[n]⟩ := List.singleton_noTrailingZero_of_ne_zero h

theorem one_noTrailingZero {base : NatGtOne} : (@one base).noTrailingZero := by
  rw [one_eq_one]
  exact noTrailingZero_singleton_of FinBase.one_ne_zero

theorem not_noTrailingZero_of {base : NatGtOne} {n : TZNumeral base}
  (h1 : n.digits ≠ []) (h2 : n.digits.getLast h1 = 0) :
  ¬ n.noTrailingZero := List.not_noTrailingZero_of h1 h2

theorem ne_zero_of_noTrailingZero_singleton {base : NatGtOne} {n : base.Fin}
  (h : noTrailingZero ⟨[n]⟩) : n ≠ 0 := List.ne_zero_of_singleton_noTrailingZero h

theorem cons_noTrailingZero_of {base : NatGtOne} {x : base.Fin} {xs : TZNumeral base}
  (h : xs.noTrailingZero ∧ (xs = 0 → x ≠ 0)) : (cons x xs).noTrailingZero := by
  simp only [noTrailingZero, eq_iff_digits_eq] at ⊢ h
  exact List.cons_noTrailingZero_of h

theorem tail_noTrailingZero_and_of {base : NatGtOne} {x : base.Fin} {xs : TZNumeral base}
  (h : (cons x xs).noTrailingZero) : xs.noTrailingZero ∧ (xs = 0 → x ≠ 0) := by
  simp only [noTrailingZero, OfNat.ofNat, Zero.zero, eq_iff_digits_eq]
  exact List.tail_noTrailingZero_and_of h

theorem cons_noTrailingZero_iff_tail_noTrailingZero_and {base : NatGtOne}
  {x : Fin base.val} {xs : TZNumeral base} :
  (cons x xs).noTrailingZero ↔ xs.noTrailingZero ∧ (xs = 0 → x ≠ 0) :=
  Iff.intro tail_noTrailingZero_and_of cons_noTrailingZero_of

/--
Examples:
```
#eval (⟨[3,2,1]⟩ : TZNumeral10).noTrailingZero
#eval (⟨[3,2,1,0]⟩ : TZNumeral10).noTrailingZero
```
-/
def decNoTrailingZero {base : NatGtOne} (n : TZNumeral base) : Decidable (noTrailingZero n) :=
  if g1 : n.digits = [] then
    isTrue (noTrailingZero_of_digits_eq_nil g1)
  else
    if g2: n.digits.getLast g1 = 0 then
      isFalse (not_noTrailingZero_of g1 g2)
    else
      isTrue (noTrailingZero_of g1 g2)

instance instDecNoTrailingZero (base : NatGtOne) (a : TZNumeral base) :
  Decidable (a.noTrailingZero) := decNoTrailingZero a

end NoTrailingZero

end TZNumeral

end NumeralsThatCanHaveTrailingZeros

section Numerals

/--
`Numeral`s are `TZNumeral`s without leading zeros, which is ensured by `noTZ`, which stands for _has no trailing zeros_.
By this, every natural number has a unique representation for the given `base`.
-/
@[ext]
structure Numeral (base : NatGtOne) extends TZNumeral base where
  /-- Proof that this numeral has no trailing zeros, ensuring a unique representation. -/
  noTZ : toTZNumeral.noTrailingZero
  deriving Repr

namespace Numeral

section ToTZNumeral

instance instCoe (base : NatGtOne) : Coe (Numeral base) (TZNumeral base) where
  coe := toTZNumeral

end ToTZNumeral

section ToString

instance {base : NatGtOne} : ToString (Numeral base) :=
  ⟨fun n ↦ n.toTZNumeral.toString⟩

end ToString

section Zero

/--
`zero` is the `Numeral` representing zero, with an empty digit list.
-/
abbrev zero {base : NatGtOne} : Numeral base := {
      toTZNumeral := TZNumeral.zero,
      noTZ := TZNumeral.zero_noTrailingZero
    }

/-
zero (represented by `[]`) is the default `Numeral` - for any base
-/
instance instInhabited (base : NatGtOne) : Inhabited (Numeral base) := ⟨zero⟩

/--
Example:
```
#eval (0 : Numeral10 ) -- { toTZNumeral := { digits := [] }, noTZ := _ }
```
-/
instance instZero (base : NatGtOne) : Zero (Numeral base) := ⟨zero⟩

theorem zero_eq_zero {base : NatGtOne} : @zero base = 0 := rfl
theorem zero_toTZNumeral_eq_TZNumeral_zero {base : NatGtOne} : (@zero base).toTZNumeral = TZNumeral.zero := rfl
theorem toTZNumeral_ofNat_zero_eq_zero {base : NatGtOne} : toTZNumeral (@OfNat.ofNat (Numeral base) 0 Zero.toOfNat0 ) = 0 := rfl
theorem toNat_zero_eq_zero {base : NatGtOne} : (@zero base).toNat = 0 := rfl

end Zero

section One

/--
`one` is the `Numeral` representing one, with a single digit `1`.
-/
abbrev one {base : NatGtOne} : Numeral base := {
    toTZNumeral := TZNumeral.one,
    noTZ := TZNumeral.one_noTrailingZero
  }

/--
use `1` for one

Example:
```
#eval (1 : Numeral10) -- { toTZNumeral := { digits := [1] }, noTZ := _ }
```
-/
instance instOne (base : NatGtOne) : One (Numeral base) where
  one := one

theorem one_eq_one {base : NatGtOne} : one = ⟨@TZNumeral.one base, TZNumeral.one_noTrailingZero⟩ := rfl
theorem one_eq_one' {base : NatGtOne} : one = (1 : Numeral base) := rfl
theorem toNat_one_eq_one {base : NatGtOne} : (@one base).toNat = 1 := rfl

end One

section Equality

theorem eq_iff_toTZNumeral_eq {base : NatGtOne} (a b : Numeral base) :
  a = b ↔ a.toTZNumeral = b.toTZNumeral := by
  constructor
  · intro h
    simp only [h]
  · intro h
    ext
    simp only [h]

theorem ne_iff_toTZNumeral_ne {base : NatGtOne} (a b : Numeral base) :
  a ≠ b ↔ a.toTZNumeral ≠ b.toTZNumeral :=
  Classical.iff_iff_not_iff_not.mp (eq_iff_toTZNumeral_eq a b)

theorem eq_iff_digits_eq {base : NatGtOne} (a b : Numeral base) :
  a = b ↔ a.digits = b.digits := by
  simp only [eq_iff_toTZNumeral_eq a b, TZNumeral.eq_iff_digits_eq]

theorem ne_iff_digits_ne {base : NatGtOne} (a b : Numeral base) :
  a ≠ b ↔ a.digits ≠ b.digits :=
  Classical.iff_iff_not_iff_not.mp (eq_iff_digits_eq a b)

/--
`decEq a b` decides whether two `Numeral`s are equal by comparing their
underlying `TZNumeral` representations.
-/
def decEq {base : NatGtOne} (a b : Numeral base) : Decidable (a = b) :=
  if g : a.toTZNumeral = b.toTZNumeral then
    isTrue ((eq_iff_toTZNumeral_eq a b).mpr g)
  else
    isFalse ((ne_iff_toTZNumeral_ne a b).mpr g)

instance instDecidableEq (base : NatGtOne) (a b : Numeral base) : Decidable (a = b) :=
  decEq a b

end Equality

section Cons

/--
puts `x` as additional digit in front of the digits of `y` if it will not create
trailing zeros
-/
def cons {base : NatGtOne} (x : Fin base.val) (y : Numeral base) : Numeral base :=
  if g : x = 0 ∧ y = 0 then
    y -- do not create trailing zeros
  else
    have h1 : x ≠ 0 ∨ y ≠ 0 := Decidable.not_and_iff_not_or_not.mp g
    have h2 : y.toTZNumeral = 0 → x ≠ 0 := by
      intro h
      cases h1 with
      | inl _ => assumption
      | inr _ =>
        rw [← TZNumeral.zero_eq_zero, ← zero_toTZNumeral_eq_TZNumeral_zero, ← eq_iff_toTZNumeral_eq] at h
        contradiction
    have h3 : (TZNumeral.cons x (y.toTZNumeral)).noTrailingZero :=
      TZNumeral.cons_noTrailingZero_of (And.intro y.noTZ h2)
    ⟨TZNumeral.cons x y, h3⟩

end Cons

end Numeral

end Numerals
