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

#eval hSub.helper base10 [0, 2] [0] 22
#eval hSub.helper base10 [0, 2] [2, 0] 20

#eval hSub.helper base10 [0, 1] [1 + 1] 9 -- [0, 0]
#eval hSub.helper base10 [0, 1] [1] (9 + 1) -- [9, 9]

#eval hSub.helper base10 [0, 1] [1 + 1] 9 -- [0, 0]
#eval hSub.helper base10 [0, 1] [1] (9 + 1) -- [9, 9]

instance {base : NatGtOne} : HSub (TZNumeral base) (TZNumeral base) (TZNumeral base) := ⟨hSub⟩
instance {base : NatGtOne} : HSub (Numeral base) (Numeral base) (TZNumeral base) := ⟨fun n ↦ fun m ↦ n.hSub m⟩
instance {base : NatGtOne} : HSub (TZNumeral base) (Numeral base) (TZNumeral base) := ⟨fun n ↦ fun m ↦ n.hSub m⟩
instance {base : NatGtOne} : HSub (Numeral base) (TZNumeral base) (TZNumeral base) := ⟨fun n ↦ fun m ↦ n.hSub m⟩

theorem hSub_helper_nil_eq {base : NatGtOne} {a : List base.Fin} :
  hSub.helper base a [] 0 = a := by
    induction a with
    | nil => rw [hSub.helper.eq_def]
    | cons x xs ih =>
      unfold hSub.helper hSub.helper.doDigit
      simp only [Nat.zero_mod, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
      simp only [Fin.eta, Nat.zero_div, List.cons.injEq, true_and]
      exact ih

theorem zero_sub {base : NatGtOne} {a : TZNumeral base} :
  0 - a = 0 := by
    simp only [HSub.hSub, hSub, zero_le, reduceIte]
    simp only [OfNat.ofNat, Zero.zero]

theorem sub_zero_of_zero_equiv {base : NatGtOne} {a : TZNumeral base} (h : 0 ≈ a) :
  a - 0 = 0 := by
    simp only [HSub.hSub, hSub, le_zero_iff_equiv_zero, h, reduceIte]
    simp only [OfNat.ofNat, Zero.zero]

theorem sub_zero_of_not_zero_equiv {base : NatGtOne} {a : TZNumeral base} (h : ¬ 0 ≈ a) :
  a - 0 = a := by
    simp only [HSub.hSub, hSub, le_zero_iff_equiv_zero, h, reduceIte, eq_iff_digits_eq]
    exact hSub_helper_nil_eq

theorem sub_zero_equiv {base : NatGtOne} {a : TZNumeral base} :
  a - 0 ≈ a := by
    if g : 0 ≈ a then
      simp only [sub_zero_of_zero_equiv g]
      exact g
    else
      simp only [sub_zero_of_not_zero_equiv g]
      exact equiv_refl

example {base : NatGtOne} :
  ∃ (a : TZNumeral base), a - 0 ≠ a := by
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

theorem sub_eq_zero_of_le {base : NatGtOne} {a b : TZNumeral base} (h: a ≤ b) :
  a - b = 0 := by
    simp only [HSub.hSub, hSub, h, reduceIte]
    simp only [OfNat.ofNat, Zero.zero]

theorem sub_eq_zero_of_equiv {base : NatGtOne} {a b : TZNumeral base} (h: a ≈ b) :
  a - b = 0 :=
    sub_eq_zero_of_le (le_of_equiv h)

theorem sub_eq_zero_of_eq {base : NatGtOne} {a b : TZNumeral base} (h: a = b) :
  a - b = 0 := by
    rw [←h]
    exact sub_eq_zero_of_equiv equiv_refl

theorem hSub_helper_cons_nil_eq_of_le {base : NatGtOne} {x : base.Fin} {xs : List base.Fin}
  {n : Nat} (h : n % base.val ≤ x.val ) : hSub.helper base (x::xs) [] n =
    ⟨x.val - n % base.val, Nat.sub_sub_lt_of 0 (n % base.val) x.isLt⟩
      :: hSub.helper base xs [] (n / base.val) := by
    simp only [hSub.helper, hSub.helper.doDigit, h, reduceDIte]

theorem hSub_helper_cons_nil_eq_of_not_le {base : NatGtOne} {x : base.Fin} {xs : List base.Fin}
  {n : Nat} (h : ¬ n % base.val ≤ x.val ) : hSub.helper base (x::xs) [] n =
    ⟨base.val + x.val - n % base.val, Nat.add_sub_lt_of_not_le base.val_pos h⟩
      :: hSub.helper base xs [] (1 + n / base.val) := by
    simp only [hSub.helper, hSub.helper.doDigit, h, reduceDIte]

theorem hSub_helper_cons_nil_eq {base : NatGtOne} {x : base.Fin} {xs : List base.Fin} {n : Nat} :
  hSub.helper base (x::xs) [] n =
    if h : n % base.val ≤ x.val then
      ⟨x.val - n % base.val, Nat.sub_sub_lt_of 0 (n % base.val) x.isLt⟩
        :: hSub.helper base xs [] (n / base.val)
    else
      ⟨base.val + x.val - n % base.val, Nat.add_sub_lt_of_not_le base.val_pos h⟩
        :: hSub.helper base xs [] (1 + n / base.val) := by
    if h : n % base.val ≤ x.val then
      simp only [h]
      exact hSub_helper_cons_nil_eq_of_le h
    else
      simp only [h]
      exact hSub_helper_cons_nil_eq_of_not_le h

theorem hSub_helper_succ_cons_eq {base : NatGtOne} {a ys : List base.Fin} {y : base.Fin}
  {n : Nat} (h : y.val + 1 < base.val) :
    hSub.helper base a (⟨y.val + 1, h⟩ :: ys) n = hSub.helper base a (y :: ys) (n + 1) := by
    unfold hSub.helper
    match a with
    | [] => simp only
    | x::xs =>
      simp only
      rw [Nat.add_assoc, Nat.add_comm 1 n]

theorem hSub_helper_zero_eq {base : NatGtOne} {a b : List base.Fin} {y : base.Fin} {n : Nat}
  (hn : n = b.toNat base) (h : n ≤ a.toNat base) :
  hSub.helper base a b 0 = hSub.helper base a [] n := by
    induction n generalizing a b with
    | zero => sorry
    | succ k ih => sorry

theorem hSub_helper_toNat_eq {base : NatGtOne} {n : Nat} {a b : List base.Fin}
  {n : Nat} (h : b.toNat base + n ≤ a.toNat base) :
  (hSub.helper base a b n).toNat base = (a.toNat base) - (b.toNat base) - n := by
    sorry

end TZNumeral
