/-
Copyright (c) 2025, 2026 Dr. Stefan Kusterer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Stefan Kusterer
-/

import Numerals.Extra
import Numerals.Basic

namespace TZNumeral

section Prune

def prune {base : NatGtOne} (a : List Nat) (n := 0) : TZNumeral base where
  digits := doDigits base (a : List Nat) (n : Nat) where
  doDigits (base : NatGtOne) (a : List Nat) (n : Nat) : List base.Fin :=
    match a, n with
    | [], 0 => []
    | [], k + 1 =>
      -- for asserting termination
      have h : 0 < k + 1 := Nat.zero_lt_succ k
      have : (k + 1) / base.val < k + 1 := Nat.div_lt_self h base.property
      FinBase.ofNat (k + 1) :: doDigits base [] ((k + 1) / base.val)
    | x::xs, n => FinBase.ofNat (x + n) :: doDigits base xs ((x + n) / base.val)
    termination_by (a.length, n)

theorem prune_do_digits_nil_zero_eq_nil {base : NatGtOne} :
  prune.doDigits base [] 0 = [] := by simp only [prune.doDigits]

theorem prune_nil_zero_eq_zero {base : NatGtOne} : prune [] 0 = @zero base := by
  simp only [prune, prune_do_digits_nil_zero_eq_nil]

theorem prune_do_digits_eq_nil_iff_eq_nil_and_eq_zero {base : NatGtOne} {a : List Nat} {n : Nat} :
  prune.doDigits base a n = [] ↔ a = [] ∧ n = 0 := by
  constructor
  · intro h
    match a, n with
    | [], 0 => exact And.intro rfl rfl
    | [], k + 1 | x::xs, n => simp only [prune.doDigits, List.cons_ne_nil] at h
  · intro h
    simp only [h.left, h.right, prune_do_digits_nil_zero_eq_nil]

theorem prune_do_digits_cons_eq {base : NatGtOne} {x n : Nat} {xs : List Nat} :
  prune.doDigits base (x :: xs) n = FinBase.ofNat (x + n) :: prune.doDigits base xs ((x + n) / base.val) := by
  simp only [prune.doDigits]

theorem prune_eq_zero_iff_eq_nil_and_eq_zero {base : NatGtOne} {a : List Nat} {n : Nat} :
  prune a n = @zero base ↔ a = [] ∧ n = 0 := by
  simp only [prune, zero, eq_iff_digits_eq]
  exact prune_do_digits_eq_nil_iff_eq_nil_and_eq_zero

theorem prune_do_digits_nil_eq_cons_of_pos {base : NatGtOne} {n : Nat} (hn : 0 < n)  :
  @prune.doDigits base [] n = FinBase.ofNat n :: (prune.doDigits base [] (n / base.val) ) := by
  match n with
  | 0 => contradiction
  | k + 1 => simp only [prune.doDigits]

theorem prune_nil_eq_cons_of_pos {base : NatGtOne} {n : Nat} (hn : 0 < n) :
  @prune base [] n = cons (FinBase.ofNat n) (prune [] (n / base.val) ) := by
  simp only [prune, cons, eq_iff_digits_eq]
  exact prune_do_digits_nil_eq_cons_of_pos hn

theorem prune_do_digits_toListAux_eq {base : NatGtOne} {a : List base.Fin} :
  prune.doDigits base a.toListNat 0 = a := by
  induction a with
  | nil => simp only [List.toListNat_nil_eq, prune_do_digits_nil_zero_eq_nil]
  | cons x xs ih =>
    have h1 : ↑x / base.val = 0 := Nat.div_eq_zero_iff.mpr (.inr (Fin.is_lt x))
    have h2 : FinBase.ofNat ↑x = x := Fin.ofNat_val_eq_self x
    simp only [List.cons_toListNat_eq, prune_do_digits_cons_eq, Nat.add_zero, h1, ih, h2]

theorem prune_toListNat_zero_cancel {base : NatGtOne} {a : TZNumeral base} : prune a.toListNat 0 = a := by
  simp only [prune, prune_do_digits_toListAux_eq]

theorem prune_do_digits_of_lt {base : NatGtOne} {n : Nat} (hn : n < base.val) :
  prune.doDigits base [] n = if n = 0 then [] else [⟨n, hn⟩] := by
  match n with
  | 0 => simp only [prune.doDigits, reduceIte]
  | k + 1 =>
    simp only [prune.doDigits, Nat.div_eq_zero_iff.mpr (.inr hn), Nat.succ_ne_zero, reduceIte]
    simp only [FinBase.ofNat, (Nat.mod_eq_iff_lt base.val_ne_zero).mpr hn]

theorem prune_of_lt {base : NatGtOne} {n : Nat} (hn : n < base.val) :
  prune [] n = if n = 0 then 0 else ⟨[⟨n, hn⟩]⟩ := by
  simp only [prune, eq_iff_digits_eq, ← zero_eq_zero, zero, prune_do_digits_of_lt hn]
  match n with
  | 0 => simp only [reduceIte]
  | k + 1 => simp only [Nat.succ_ne_zero, reduceIte]

end Prune

section NoTrailingZero_Prune

theorem prune_do_digits_nil_noTrailingZero {base : NatGtOne} {n : Nat} :
  (prune.doDigits base [] n).noTrailingZero := by
  induction n using Nat.strongRecOn with
  | _ l ihl =>
    match gl : l with
    | 0 => simp only [prune_do_digits_nil_zero_eq_nil]; exact List.nil_noTrailingZero
    | k + 1 =>
      simp only [prune.doDigits]
      have h1 : (k + 1) / base.val < k + 1  := Nat.div_lt_self (Nat.succ_pos k) base.property
      if g : (k + 1) / base.val = 0 then
        have h2 : prune.doDigits base [] ((k + 1) / base.val) = [] :=
          (@prune_do_digits_eq_nil_iff_eq_nil_and_eq_zero base).mpr (And.intro rfl g)
        have h3 : FinBase.ofNat (k + 1) ≠ base.zero :=
          FinBase.ofNat_ne_zero_of_div_zero_of_ne g (Nat.succ_ne_zero k)
        have h4 : List.noTrailingZero (prune.doDigits base [] ((k + 1) / base.val))
                    ∧ (@prune.doDigits base [] ((k + 1) / base.val)  = [] → FinBase.ofNat (k + 1) ≠ base.zero) :=
          And.intro (ihl ((k + 1) / base.val) h1) (fun _ : prune.doDigits base [] ((k + 1) / base.val) = [] => h3)
        exact List.cons_noTrailingZero_of h4
      else
        have h2 : ¬(([] : List Nat) = [] ∧ (k + 1) / base.val = 0) := by
          intro h
          exact absurd h.right g
        have h3 : @prune.doDigits base [] ((k + 1) / base.val) ≠ [] :=
          Classical.imp_iff_not_imp_not.mp prune_do_digits_eq_nil_iff_eq_nil_and_eq_zero.mp h2
        have h4 : List.noTrailingZero (prune.doDigits base [] ((k + 1) / base.val) )
                    ∧ (prune.doDigits base [] ((k + 1) / base.val)  = [] → FinBase.ofNat (k + 1) ≠ base.zero) :=
          And.intro (ihl ((k + 1) / base.val) h1) (fun t : prune.doDigits base [] ((k + 1) / base.val) = [] => absurd t h3)
        exact List.cons_noTrailingZero_of h4

theorem prune_nil_noTrailingZero {base : NatGtOne} {n : Nat} : (@prune base [] n).noTrailingZero := by
  unfold prune noTrailingZero
  exact prune_do_digits_nil_noTrailingZero

theorem prune_do_digits_noTrailingZero_of_noTrailingZero {base : NatGtOne} {n : Nat} {a : List Nat} (h : a.noTrailingZero) :
  (prune.doDigits base a n).noTrailingZero := by
  induction a generalizing n with
  | nil => exact prune_do_digits_nil_noTrailingZero
  | cons x xs iha =>
    simp only [prune.doDigits]
    have h1 : xs.noTrailingZero ∧ (xs = [] → x ≠ 0) := List.tail_noTrailingZero_and_of h
    have h2 : (prune.doDigits base xs ((x + n) / base.val) ).noTrailingZero  := iha h1.left
    simp only [List.cons_noTrailingZero_iff_noTrailingZero_and, h2, true_and]
    intro h
    simp only [prune_do_digits_eq_nil_iff_eq_nil_and_eq_zero] at h
    have h3 : x ≠ 0 := h1.right h.left
    have h4 : 0 < x := Nat.pos_of_ne_zero h3
    have h5 : 0 < x + n := Nat.add_pos_left h4 n
    have h6 : x + n ≠ 0 := Nat.ne_zero_iff_zero_lt.mpr h5
    have h7 : (x + n) % base.val ≠ 0 := Nat.mod_ne_zero_of_one_lt_of_div_zero_of_ne base.property h.right h6
    intro h8
    exact absurd ((FinBase.ofNat_eq_zero_iff_mod_eq_zero (x + n)).mp h8) h7

end NoTrailingZero_Prune

section ToNat_Prune

theorem prune_do_digits_nil_toNat_eq {base : NatGtOne} {n : Nat} :
  (prune.doDigits base [] n).toNat base = n := by
  induction n using Nat.strongRecOn with
  | _ l ih =>
    match gl : l with
    | 0 =>
      simp only [prune_do_digits_nil_zero_eq_nil]
      exact List.toNat_nil_eq
    | k + 1 =>
      have : (k + 1) / base.val < k + 1 := Nat.div_lt_self (Nat.succ_pos k) base.property
      simp only [prune.doDigits, List.cons_toNat_eq, ih ((k + 1) / base.val) this]
      calc CoeOut.coe (FinBase.ofNat (k + 1)) + base.val * ((k + 1) / base.val)
          = (k + 1) % base.val + base.val * ((k + 1) / base.val) := by rw [FinBase.coeToNat_ofNat_eq_mod]
        _ = base.val * ((k + 1) / base.val) + (k + 1) % base.val := Nat.add_comm ((k + 1) % base.val) (base.val * ((k + 1) / base.val))
        _ = k + 1 := Nat.div_add_mod (k + 1) base.val

theorem prune_do_digits_toNat_eq {base : NatGtOne} {a : List Nat} {n : Nat} :
  (prune.doDigits base a n).toNat base = n + (prune.doDigits base a 0).toNat base := by
  induction a generalizing n with
  | nil => simp only [prune_do_digits_nil_toNat_eq, Nat.add_zero]
  | cons x xs ih =>
    simp only [prune_do_digits_cons_eq, List.cons_toNat_eq, Nat.add_zero, FinBase.coeToNat_ofNat_eq_mod]
    rw [@ih ((x + n) / base.val), @ih (x / base.val)]
    calc (x + n) % base.val + base.val * ((x + n) / base.val + (prune.doDigits base xs 0).toNat base)
        = (x + n) % base.val + (base.val * ((x + n) / base.val) + base.val * (prune.doDigits base xs 0).toNat base) := by
          rw [Nat.left_distrib base.val ((x + n) / base.val) ((prune.doDigits base xs 0).toNat base)]
      _ = (x + n) % base.val + base.val * ((x + n) / base.val) + base.val * (prune.doDigits base xs 0).toNat base := by
          rw [← Nat.add_assoc ((x + n) % base.val) (base.val * ((x + n) / base.val)) (base.val * (prune.doDigits base xs 0).toNat base)]
      _ = base.val * ((x + n) / base.val) + (x + n) % base.val + base.val * (prune.doDigits base xs 0).toNat base := by
          rw [Nat.add_comm ((x + n) % base.val) (base.val * ((x + n) / base.val))]
      _ = (x + n) + base.val * (prune.doDigits base xs 0).toNat base := by
          rw [Nat.div_add_mod (x + n) base.val]
      _ = (n + x) + base.val * (prune.doDigits base xs 0).toNat base := by
          rw [Nat.add_comm x n]
      _ = n + (x + base.val * (prune.doDigits base xs 0).toNat base) := by
          rw [Nat.add_assoc n x (base.val * (prune.doDigits base xs 0).toNat base)]
      _ = n + (base.val * (x / base.val) + x % base.val + base.val * (prune.doDigits base xs 0).toNat base) := by
          rw [Nat.div_add_mod x base.val]
      _ = n + (x % base.val + base.val * (x / base.val) + base.val * (prune.doDigits base xs 0).toNat base) := by
          rw [Nat.add_comm (base.val * (x / base.val)) (x % base.val)]
      _ = n + (x % base.val + (base.val * (x / base.val) + base.val * (prune.doDigits base xs 0).toNat base)) := by
          rw [Nat.add_assoc (x % base.val) (base.val * (x / base.val)) (base.val * (prune.doDigits base xs 0).toNat base)]
      _ = n + (x % base.val + base.val * (x / base.val + (prune.doDigits base xs 0).toNat base)) := by
          rw [← Nat.left_distrib base.val (x / base.val) ((prune.doDigits base xs 0).toNat base)]

theorem toNat_prune_eq_add_toNat_prune_zero {base : NatGtOne} {a : TZNumeral base} {n : Nat}  :
  @toNat base (prune a.toListNat n) = n + @toNat base (prune a.toListNat 0) := by
  simp only [prune, toNat, toListNat]
  exact prune_do_digits_toNat_eq

theorem toNat_prune_eq_add_toNat {base : NatGtOne} {a : TZNumeral base} {n : Nat}  :
  @toNat base (prune a.toListNat n) = n + a.toNat := by
  rw [toNat_prune_eq_add_toNat_prune_zero]
  simp only [prune_toListNat_zero_cancel]

theorem toNat_prune_nil_eq_add_toNat {base : NatGtOne} {n : Nat}  :
  @toNat base (prune [] n) = n := @toNat_prune_eq_add_toNat base zero n

end ToNat_Prune

end TZNumeral
