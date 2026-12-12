/-
Copyright (c) 2025, 2026 Dr. Stefan Kusterer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Stefan Kusterer
-/

import Numerals.Basic
import Numerals.Orders

namespace TZNumeral

def hSub {base : NatGtOne} (a b : TZNumeral base) : TZNumeral base where
  digits := if a ≤ b then [] else helper base a.digits b.digits 0 where
    helper (base : NatGtOne) (a b : List base.Fin) (n : Nat) : List base.Fin :=
      let rec checkForCarry (base : NatGtOne) (x y : base.Fin) (xs ys : List base.Fin) (n : Nat) : List base.Fin :=
        let n' := n % base.val
        if g : y.val + n' ≤ x.val then
          /- assert that the value is not changed via the cast to `Fin base.val` which performs ... % base.val -/
          have : x.val - y.val - n' < base.val := Nat.sub_sub_lt_of y.val n' x.isLt
          /- for the head of the list, explicitly construct an element of `Fin base.val` instead of using the
             cast from `Nat` to `Fin base.val`, which would provide the same result -/
          ⟨x.val - y.val - n', this⟩ :: (helper base xs ys (n / base.val))
        else
          have : base.val + x.val - y.val - n' < base.val := Nat.add_sub_sub_lt_of_not_le base.val_pos g
          ⟨base.val + x.val - y.val - n', this⟩ :: (helper base xs ys (1 + n / base.val))
      match a, b with
      | [], _ => []
      | x::xs, [] => checkForCarry base x base.zero xs [] n
      | x::xs, y::ys => checkForCarry base x y xs ys n

def hSub' {base : NatGtOne} (a b : TZNumeral base) : TZNumeral base where
  digits := if a ≤ b then [] else helper base a.digits b.digits 0 where
    helper (base : NatGtOne) (a b : List base.Fin) (n : Nat) : List base.Fin :=
      let rec doDigit (base : NatGtOne) (x : base.Fin) (xs ys : List base.Fin) (n : Nat) : List base.Fin :=
        if g : n % base.val ≤ x.val then
          have : x.val - n % base.val < base.val := Nat.sub_lt_of_lt x.isLt
          ⟨x.val - n % base.val, this⟩ :: (helper base xs ys (n / base.val))
        else
          have : base.val + x.val - n % base.val < base.val := Nat.add_sub_lt_of_not_le base.val_pos g
          ⟨base.val + x.val - n % base.val, this⟩ :: (helper base xs ys (1 + n / base.val))
      match a, b with
      | [], _ => [] -- b ~ [] due to b < a
      | x::xs, [] => doDigit base x xs [] n
      | x::xs, y::ys => doDigit base x xs ys (y.val + n)

#eval hSub'.helper base10 [0, 2] [0] 22
#eval hSub'.helper base10 [0, 2] [2, 0] 20

#eval hSub'.helper base10 [0, 1] [1 + 1] 9 -- [0, 0]
#eval hSub'.helper base10 [0, 1] [1] (9 + 1) -- [9, 9]

#eval hSub.helper base10 [0, 1] [1 + 1] 9 -- [0, 0]
#eval hSub.helper base10 [0, 1] [1] (9 + 1) -- [9, 9]

instance {base : NatGtOne} : HSub (TZNumeral base) (TZNumeral base) (TZNumeral base) := ⟨hSub⟩
instance {base : NatGtOne} : HSub (Numeral base) (Numeral base) (TZNumeral base) := ⟨fun n ↦ fun m ↦ n.hSub m⟩
instance {base : NatGtOne} : HSub (TZNumeral base) (Numeral base) (TZNumeral base) := ⟨fun n ↦ fun m ↦ n.hSub m⟩
instance {base : NatGtOne} : HSub (Numeral base) (TZNumeral base) (TZNumeral base) := ⟨fun n ↦ fun m ↦ n.hSub m⟩

theorem hSub_helper_nil_eq {base : NatGtOne} {a : List base.Fin} : hSub.helper base a [] 0 = a := by
  induction a with
  | nil => rw [hSub.helper.eq_def]
  | cons x xs ih =>
    rw [hSub.helper.eq_def]
    simp only [hSub.helper.checkForCarry, NatGtOne.zero_coe_eq, Nat.zero_add, Nat.sub_zero]
    simp only [Nat.zero_mod, Nat.add_zero, Nat.zero_le, ↓reduceDIte, Nat.sub_zero, Fin.eta]
    simp only [Nat.zero_div, List.cons.injEq, true_and]
    exact ih

theorem zero_sub {base : NatGtOne} {a : TZNumeral base} : 0 - a = 0 := by
  simp only [HSub.hSub, hSub, zero_le, reduceIte]
  simp only [OfNat.ofNat, Zero.zero]

theorem sub_zero_of_zero_equiv {base : NatGtOne} {a : TZNumeral base} (h : 0 ≈ a) : a - 0 = 0 := by
  simp only [HSub.hSub, hSub, le_zero_iff_equiv_zero, h, reduceIte]
  simp only [OfNat.ofNat, Zero.zero]

theorem sub_zero_of_not_zero_equiv {base : NatGtOne} {a : TZNumeral base} (h : ¬ 0 ≈ a) : a - 0 = a := by
  simp only [HSub.hSub, hSub, le_zero_iff_equiv_zero, h, reduceIte, eq_iff_digits_eq]
  exact hSub_helper_nil_eq

theorem sub_zero_equiv {base : NatGtOne} {a : TZNumeral base} : a - 0 ≈ a := by
  if g : 0 ≈ a then
    simp only [sub_zero_of_zero_equiv g]
    exact g
  else
    simp only [sub_zero_of_not_zero_equiv g]
    exact equiv_refl

example {base : NatGtOne} : ∃ (a : TZNumeral base), a - 0 ≠ a := by
  let a : TZNumeral base := ⟨[base.zero]⟩
  have h1 : 0 ≈ a := by
    rw [equiv_zero_iff]
    simp only [a, List.all_eq_true, List.forall_mem_singleton, beq_iff_eq]
    simp only [NatGtOne.zero, OfNat.ofNat, FinBase.ofNat, Nat.zero_mod]
  have h2 : 0 ≠ a := by
    intro h
    simp only [OfNat.ofNat, Zero.zero, zero, a, eq_iff_digits_eq] at h
    exact absurd (Eq.symm h) (List.cons_ne_nil _ [])
  have h3 : a - 0 ≠ a := by rw [sub_zero_of_zero_equiv h1]; exact h2
  exact Exists.intro a h3

theorem sub_eq_zero_of_le {base : NatGtOne} {a b : TZNumeral base} (h: a ≤ b) : a - b = 0 := by
  simp only [HSub.hSub, hSub, h, reduceIte]
  simp only [OfNat.ofNat, Zero.zero]

theorem sub_eq_zero_of_equiv {base : NatGtOne} {a b : TZNumeral base} (h: a ≈ b) : a - b = 0 :=
  sub_eq_zero_of_le (le_of_equiv h)

theorem sub_eq_zero_of_eq {base : NatGtOne} {a b : TZNumeral base} (h: a = b) : a - b = 0 := by
  rw [←h]
  exact sub_eq_zero_of_equiv equiv_refl

theorem hSub_helper_cons_nil_eq {base : NatGtOne} {x : base.Fin} {xs : List base.Fin} {n : Nat}:
  hSub.helper base (x::xs) [] n =
    if g : n % base.val ≤ x.val then
      have : x.val - n % base.val < base.val := Nat.sub_sub_lt_of 0 (n % base.val) x.isLt
      ⟨x.val - n % base.val, this⟩ :: hSub.helper base xs [] (n / base.val)
    else
      have : base.val + x.val - n % base.val < base.val := Nat.add_sub_lt_of_not_le base.val_pos g
      ⟨base.val + x.val - n % base.val, this⟩ :: hSub.helper base xs [] (1 + n / base.val) := by
  simp only [hSub.helper, hSub.helper.checkForCarry, NatGtOne.zero]
  simp only [Nat.zero_add, Nat.sub_zero]

theorem hSub_helper_succ_cons_succ_cons_eq {base : NatGtOne} {x y : base.Fin} {xs ys : List base.Fin} {n : Nat}
  (hx : x.val + 1 < base.val) (hy : y.val + 1 < base.val) :
  hSub.helper base (⟨x.val + 1, hx⟩ :: xs) (⟨y.val + 1, hy⟩ :: ys) n
    = hSub.helper base (x :: xs) (y :: ys) n := by
  unfold hSub.helper hSub.helper.checkForCarry
  if g : y.val + n % base.val ≤ x.val  then
    have : y.val + 1 + n % base.val ≤ x.val + 1 := by
      rw [Nat.add_assoc]
      rw (occs := .pos [2]) [Nat.add_comm]
      rw [← Nat.add_assoc]
      simp only [Nat.add_le_add_right g 1]
    simp only [g, this, reduceDIte, Nat.add_sub_add_right x.val 1 y.val]
  else
    have h1 : x.val < y.val + n % base.val := Nat.lt_of_not_le g
    have h2 : x.val + 1 < y.val + 1 + n % base.val := by
      rw [Nat.add_assoc]
      rw (occs := .pos [3]) [Nat.add_comm]
      rw [← Nat.add_assoc]
      simp only [Nat.add_lt_add_right h1 1]
    have h3 : ¬ y.val + 1 + n % base.val ≤ x.val + 1 := Nat.not_le_of_lt h2
    simp only [g, h3, reduceDIte, ← Nat.add_assoc, Nat.add_sub_add_right (base.val + x.val) 1 y.val]

theorem hSub_helper_checkForCarry_succ_eq_of_lt_of_lt {base : NatGtOne} {x y : base.Fin}
  {xs ys : List base.Fin} {n : Nat} (hy : y.val + 1 < base.val) (h : n + 1 < base.val) :
  hSub.helper.checkForCarry base x ⟨Fin.toNat y + 1, hy⟩ xs ys n = hSub.helper.checkForCarry base x y xs ys (n + 1) := by
  have h1 : n < base.val := Nat.lt_of_succ_lt h
  have h2 : (n + 1) % base.val = n + 1 := Nat.mod_eq_of_lt h
  have h3 : n % base.val = n := Nat.mod_eq_of_lt h1
  have h4 : ↑y + 1 + n = ↑y + (n + 1) := by
    calc ↑y + 1 + n = ↑y + (1 + n) := Nat.add_assoc ↑y 1 n
      _ = ↑y + (n + 1) := by rw [Nat.add_comm 1 n]
  have h5 : ↑x - (↑y + 1) - n = ↑x - ↑y - (n + 1) := by
    calc ↑x - (↑y + 1) - n = ↑x - ↑y - 1 - n := by rw [Nat.sub_add_eq ↑x ↑y 1]
      _ = ↑x - ↑y - (1 + n) := by rw [← Nat.sub_add_eq (↑x - ↑y) 1 n]
      _ = ↑x - ↑y - (n + 1) := by rw [Nat.add_comm 1 n]
  have h6 : base.val + ↑x - (↑y + 1) - n = base.val + ↑x - ↑y - (n + 1) := by
    calc base.val + ↑x - (↑y + 1) - n = base.val + ↑x - ↑y - 1 - n := by rw [Nat.sub_add_eq (base.val + ↑x) ↑y 1]
      _ = base.val + ↑x - ↑y - (1 + n) := by rw [← Nat.sub_add_eq (base.val + ↑x - ↑y) 1 n]
      _ = base.val + ↑x - ↑y - (n + 1) := by rw [Nat.add_comm 1 n]
  unfold hSub.helper.checkForCarry
  simp only [h2, h3, h4]
  split
  · rename _ => g1; split
    · rename _=> g2 -- case isTrue.isTrue
      simp only [Fin.toNat_eq_val, List.cons.injEq, Fin.mk.injEq]
      simp only [Nat.div_eq_zero_iff.mpr (.inr h1), Nat.div_eq_zero_iff.mpr (.inr h), and_true]
      exact h5
    · rename _=> g2; exact absurd g1 g2 -- case isTrue.isFalse
  · rename _=> g1; split
    · rename _=> g2; exact absurd g2 g1 -- case isFalse.isTrue
    · rename _=> g2 -- case isFalse.isFalse
      simp only [Fin.toNat_eq_val, List.cons.injEq, Fin.mk.injEq]
      simp only [Nat.div_eq_zero_iff.mpr (.inr h1), Nat.div_eq_zero_iff.mpr (.inr h), and_true]
      exact h6

#eval hSub.helper.checkForCarry base10 0 (1 + 1) [1] [] 9 -- 10 - 2 - 9 = 0 [0, 0]
#eval hSub.helper.checkForCarry base10 0 1 [1] [] (9 + 1) -- 10 - 1 - 10 = - 1 [9, 9]

#eval hSub.helper base10 [0, 1] [1 + 1] 9 -- [0, 0]
#eval hSub.helper base10 [0, 1] [1] (9 + 1) -- [9, 9]

#eval @hSub base10 [0, 1].toTZNumeral [1, 1].toTZNumeral -- 10 - 11 = 0

def x : base10.Fin := ⟨9, by  decide⟩
#eval x

def xs : List  base10.Fin := [base10.one]
#eval xs

def y : base10.Fin := base10.zero
#eval y

def ys : List base10.Fin := [base10.zero]
#eval ys

def n : Nat := 9
#eval n

#eval ↑x - (Fin.toNat y + 1) - n
#eval ↑x - ↑y

#eval hSub.helper.checkForCarry base10 x (y + 1) xs ys n
#eval hSub.helper.checkForCarry base10 x y xs ys (n + 1)

theorem hSub_helper_checkForCarry_succ_eq_of_lt_of_le_toNat {base : NatGtOne} {x y : base.Fin}
  {xs ys : List base.Fin} {n : Nat} (hy : y.val + 1 < base.val) (h : (y :: ys).toNat base + n + 1 ≤ (x :: xs).toNat base) :
  hSub.helper.checkForCarry base x ⟨Fin.toNat y + 1, hy⟩ xs ys n = hSub.helper.checkForCarry base x y xs ys (n + 1) := by
  induction n using Nat.strongRecOn generalizing x xs y ys with
  | _ n ih =>
    if g: n = 0 then
      have hl: n + 1 < base.val := by simp only [g, Nat.zero_add]; exact base.property
      exact hSub_helper_checkForCarry_succ_eq_of_lt_of_lt hy hl
    else
      have h1: (⟨y.val + 1, hy⟩ :: ys).toNat base + n ≤ (x :: xs).toNat base := by
        calc (⟨y.val + 1, hy⟩ :: ys).toNat base + n = 1 + (y :: ys).toNat base + n := by rw [List.add_cons_toNat_eq hy]
          _ = 1 + ((y :: ys).toNat base + n) := Nat.add_assoc 1 ((y :: ys).toNat base) n
          _ = (y :: ys).toNat base + (1 + n) := Nat.add_left_comm 1 ((y :: ys).toNat base) n
          _ = (y :: ys).toNat base + (n + 1) := by rw [Nat.add_comm 1 n]
          _ = (y :: ys).toNat base + n + 1 := by rw[← Nat.add_assoc ((y :: ys).toNat base) n 1]
          _ ≤ (x :: xs).toNat base := h

      sorry

theorem hSub_helper_succ_cons_eq {base : NatGtOne} {a ys : List base.Fin} {y : base.Fin} {n : Nat}
  (hy : y.val + 1 < base.val) (h : (⟨y.val + 1, hy⟩ :: ys).toNat base + n ≤ a.toNat base) :
  hSub.helper base a (⟨y.val + 1, hy⟩ :: ys) n = hSub.helper base a (y :: ys) (n + 1) := by
  unfold hSub.helper
  match a with
  | [] => simp only
  | x::xs =>
    simp only
    have hn : n + 1 < base.val := by sorry
    exact hSub_helper_checkForCarry_succ_eq_of_lt_of_lt hy hn

theorem hSub_helper_add_cons_eq {base : NatGtOne} {a ys : List base.Fin} {y : base.Fin} {n : Nat} (h : y.val + n < base.val) :
  hSub.helper base a (⟨y.val + n, h⟩ :: ys) n = hSub.helper base a (y :: ys) n := by
  induction n generalizing a y ys with
  | zero => simp only [Nat.add_zero, Fin.eta]
  | succ k ih => sorry

theorem hSub_helper_toNat_eq {base : NatGtOne} {n : Nat} {a b : List base.Fin} {n : Nat} (h : b.toNat base + n ≤ a.toNat base) :
  (hSub.helper base a b n).toNat base = (a.toNat base) - (b.toNat base) - n := by sorry

end TZNumeral
