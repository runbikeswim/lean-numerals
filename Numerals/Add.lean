/-
Copyright (c) 2025, 2026 Dr. Stefan Kusterer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Stefan Kusterer
-/

import Numerals.Extra
import Numerals.Basic
import Numerals.Prune
import Numerals.OfNat
import Numerals.Equiv

namespace TZNumeral

section AddAllDigits

def addAllDigits {base : NatGtOne} (a b : TZNumeral base) : List Nat :=
  doDigits base a.digits b.digits where
  doDigits (base : NatGtOne) : List base.Fin → List base.Fin → List Nat
  | [], [] => []
  | x::xs, [] => ↑x::(doDigits base xs [])
  | [], y::ys => ↑y::(doDigits base [] ys)
  | x::xs, y::ys => (↑x + ↑y)::(doDigits base xs ys)

theorem addAllDigits_do_digits_nil_nil_eq_nil {base : NatGtOne} :
  addAllDigits.doDigits base [] [] = []  := by simp only [addAllDigits.doDigits]

theorem addAllDigits_zero_zero_eq_nil {base : NatGtOne} :
  @addAllDigits base 0 0 = []  := by
  simp only [addAllDigits, OfNat.ofNat, ofNat, prune, prune.doDigits]
  exact addAllDigits_do_digits_nil_nil_eq_nil

theorem addAllDigits_do_digits_cons_ne_nil {base : NatGtOne} {x : base.Fin} {xs b : List base.Fin} :
  addAllDigits.doDigits base (x::xs) b ≠ [] := by
  match b with
  | [] =>
    simp only [addAllDigits.doDigits]
    exact List.cons_ne_nil (↑x : Nat) (addAllDigits.doDigits base xs [])
  | y::ys =>
    simp only [addAllDigits.doDigits]
    exact List.cons_ne_nil (↑x + ↑y : Nat) (addAllDigits.doDigits base xs ys)

theorem cons_addAllDigits_ne_nil {base : NatGtOne} {x : base.Fin} {xs b : TZNumeral base} :
  (cons x xs).addAllDigits b ≠ [] := addAllDigits_do_digits_cons_ne_nil

theorem addAllDigits_do_digits_nil_comm {base : NatGtOne} {a : List base.Fin} :
  addAllDigits.doDigits base a [] = addAllDigits.doDigits base [] a := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [addAllDigits.doDigits, ih]

theorem addAllDigits_do_digits_comm {base : NatGtOne} {a b : List base.Fin} :
  addAllDigits.doDigits base a b = addAllDigits.doDigits base b a := by
  induction a generalizing b with
  | nil => simp only [addAllDigits_do_digits_nil_comm]
  | cons x xs ih =>
    match b with
    | [] => simp only [addAllDigits_do_digits_nil_comm]
    | y::ys => simp only [addAllDigits.doDigits, Nat.add_comm, ih]

theorem addAllDigits_comm {base : NatGtOne} {a b : TZNumeral base} :
  a.addAllDigits b = b.addAllDigits a := addAllDigits_do_digits_comm

theorem addAllDigits_do_digits_nil_eq_toListNat {base : NatGtOne} {a : List base.Fin} :
  addAllDigits.doDigits base a [] = a.toListNat := by
  induction a with
  | nil => simp only [addAllDigits.doDigits, List.toListNat_nil_eq]
  | cons x xs ih =>
    simp only [addAllDigits.doDigits, ih]
    exact List.cons_eq_cons.mpr (And.intro rfl rfl)

theorem addAllDigits_zero_eq_toListAux {base : NatGtOne} {a : TZNumeral base} :
  a.addAllDigits 0 = a.toListNat := by
  simp only [OfNat.ofNat, ofNat, addAllDigits, toListNat, prune_nil_zero_eq_zero]
  exact addAllDigits_do_digits_nil_eq_toListNat

theorem addAllDigits_do_digits_eq_nil_iff_eq_nil_and_eq_nil {base : NatGtOne} {a b : List base.Fin} :
  addAllDigits.doDigits base a b = [] ↔ a = [] ∧ b = [] := by
  constructor
  · intro h
    match a, b with
    | [], [] => exact And.intro rfl rfl
    | x::xs, b =>
      have : addAllDigits.doDigits base (x :: xs) b ≠ [] := addAllDigits_do_digits_cons_ne_nil
      contradiction
    | [], y::ys =>
      have : addAllDigits.doDigits base [] (y::ys) ≠ [] := by
        rw [← addAllDigits_do_digits_nil_comm]
        exact addAllDigits_do_digits_cons_ne_nil
      contradiction
  . intro h
    simp only [h.left, h.right, addAllDigits.doDigits]

theorem addAllDigits_eq_nil_iff_eq_zero_and_eq_zero {base : NatGtOne} {a b : TZNumeral base} :
  a.addAllDigits b = [] ↔ a = 0 ∧ b = 0 := by
  simp only [OfNat.ofNat, eq_iff_digits_eq, OfNat.ofNat, ofNat, prune_nil_zero_eq_zero]
  exact addAllDigits_do_digits_eq_nil_iff_eq_nil_and_eq_nil

theorem addAllDigits_do_digits_cons_cons_eq {base : NatGtOne} {x y : base.Fin} {xs ys : List base.Fin} :
  addAllDigits.doDigits base (x::xs) (y::ys) = (↑x + ↑y : Nat)::(addAllDigits.doDigits base xs ys) := by
  simp only [addAllDigits.doDigits]

end AddAllDigits

section NoTrailingZero_addAllDigits

theorem addAllDigits_do_digits_noTrailingZero_of_noTrailingZero_and_noTrailingZero
  {base : NatGtOne} {a b : List base.Fin} (h : a.noTrailingZero ∧ b.noTrailingZero) :
  (addAllDigits.doDigits base a b).noTrailingZero := by
  induction a generalizing b with
  | nil =>
    match b with
    | [] => intro h1; exact absurd addAllDigits_do_digits_nil_nil_eq_nil h1
    | y::ys =>
      simp only [addAllDigits_do_digits_comm, addAllDigits_do_digits_nil_eq_toListNat]
      exact List.noTrailingZero_imp_toListNat_noTrailingZero (y::ys) h.right
  | cons x xs ih =>
    match b with
    | [] =>
      simp only [addAllDigits_do_digits_nil_eq_toListNat]
      exact List.noTrailingZero_imp_toListNat_noTrailingZero (x::xs) h.left
    | y::ys =>
      rw [List.cons_noTrailingZero_iff_noTrailingZero_and, List.cons_noTrailingZero_iff_noTrailingZero_and] at h
      simp only [addAllDigits_do_digits_cons_cons_eq, List.cons_noTrailingZero_iff_noTrailingZero_and]
      have h1 : (addAllDigits.doDigits base xs ys).noTrailingZero := ih (And.intro h.left.left h.right.left)
      have h2 : addAllDigits.doDigits base xs ys = [] → x ≠ 0 ∧ y ≠ 0 := by
        rw [addAllDigits_do_digits_eq_nil_iff_eq_nil_and_eq_nil]
        intro h3
        exact And.intro (h.left.right h3.left) (h.right.right h3.right)
      have h3 : x ≠ 0 → ↑x ≠ (0 : Nat) := FinBase.ne_zero_imp_coeToNat_ne_zero x
      have h4 : ↑x ≠ (0 : Nat) → ↑x + ↑y ≠ (0 : Nat) := by
        intro h5
        exact Nat.add_ne_zero_of_ne_zero h5 (y : Nat)
      exact And.intro h1 (fun t ↦ h4 (h3 (h2 t).left))

end NoTrailingZero_addAllDigits

section ToNat_AddAllDigits

theorem addAllDigits_do_digits_toNat_distrib {base : NatGtOne} {a b : List base.Fin} :
  (addAllDigits.doDigits base a b).toNat base = a.toNat base + b.toNat base := by
  induction a generalizing b with
  | nil =>
    simp only [List.toNat_nil_eq, addAllDigits_do_digits_comm, addAllDigits_do_digits_nil_eq_toListNat]
    simp only [Nat.zero_add, List.toListNat_toNat_eq_toNat]
  | cons x xs ih =>
    match b with
    | [] =>
      simp only [List.toNat_nil_eq, addAllDigits_do_digits_nil_eq_toListNat]
      simp only [Nat.add_zero, List.toListNat_toNat_eq_toNat]
    | y::ys =>
      simp only [addAllDigits_do_digits_cons_cons_eq, List.cons_toNat_eq, ih, Nat.mul_add]
      calc ↑x + ↑y + (base.val * xs.toNat base + base.val * ys.toNat base)
          = ↑x + ↑y + base.val * xs.toNat base + base.val * ys.toNat base := by
            rw [← Nat.add_assoc]
        _ = ↑x + (↑y + base.val * xs.toNat base) + base.val * ys.toNat base := by
            rw [← Nat.add_assoc]
        _ = ↑x + (base.val * xs.toNat base + ↑y) + base.val * ys.toNat base := by
            rw (occs := .pos [3]) [Nat.add_comm]
        _ = ↑x + base.val * xs.toNat base + ↑y + base.val * ys.toNat base := by
            rw [← Nat.add_assoc]
        _ = ↑x + base.val * xs.toNat base + (↑y + base.val * ys.toNat base) := by
            rw [← Nat.add_assoc]

theorem addAllDigits_toNat_distrib {base : NatGtOne} {a b : TZNumeral base} :
  (addAllDigits a b).toNat base = a.toNat + b.toNat := addAllDigits_do_digits_toNat_distrib

end ToNat_AddAllDigits

section Add

def hAdd {base : NatGtOne} (n m : TZNumeral base) : TZNumeral base where
  digits := doDigits base n.digits m.digits 0 where
  doDigits (base : NatGtOne) (a b : List base.Fin) (n : Nat) : List base.Fin :=
  match a, b, n with
  | [], [], 0 => []
  | [], [], k + 1 =>
    -- for asserting termination
    have h : 0 < k + 1 := Nat.zero_lt_succ k
    have : (k + 1) / base.val < k + 1 := Nat.div_lt_self h base.property
    FinBase.ofNat (k + 1) :: doDigits base [] [] ((k + 1) / base.val)
  | x::xs, [], n => FinBase.ofNat (x + n) :: doDigits base xs [] ((x + n) / base.val)
  | [], y::ys, n => FinBase.ofNat (y + n) :: doDigits base [] ys ((y + n) / base.val)
  | x::xs, y::ys, n => FinBase.ofNat (x + y + n) :: doDigits base xs ys ((x + y + n) / base.val)
  termination_by (a.length + b.length, n)

instance instHAddTZNumerals {base : NatGtOne} :
  HAdd (TZNumeral base) (TZNumeral base) (TZNumeral base) := ⟨hAdd⟩

theorem hAdd_do_digits_nil_nil_eq {base : NatGtOne} {n : Nat} (h : n ≠ 0) :
  hAdd.doDigits base [] [] n = FinBase.ofNat n :: hAdd.doDigits base [] [] (n / base.val) := by
  match n with
  | 0 => contradiction
  | k + 1 => simp only [hAdd.doDigits]

theorem hAdd_do_digits_nil_comm {base : NatGtOne} {a : List base.Fin} {n : Nat} :
  hAdd.doDigits base a [] n = hAdd.doDigits base [] a n := by
  induction a generalizing n with
  | nil => rfl
  | cons x xs ih => simp only [hAdd.doDigits, ih]

theorem hAdd_do_digits_comm {base : NatGtOne} {a b : List base.Fin} {n : Nat} :
  hAdd.doDigits base a b n = hAdd.doDigits base b a n := by
  induction a generalizing b n with
  | nil => simp only [hAdd_do_digits_nil_comm]
  | cons x xs ih =>
    match b, n with
    | [], n => simp only [hAdd_do_digits_nil_comm]
    | y::ys, n => simp only [hAdd.doDigits, Nat.add_comm, ih]

theorem add_comm {base : NatGtOne} {a b : TZNumeral base} :
  a + b = b + a := by
  simp only [HAdd.hAdd, hAdd, eq_iff_digits_eq]
  exact hAdd_do_digits_comm

theorem hAdd_do_digits_eq_nil_iff {base : NatGtOne} {a b : List base.Fin} {n : Nat} :
  hAdd.doDigits base a b n = [] ↔ a = [] ∧ b = [] ∧ n = 0 := by
  constructor
  · intro h
    match a, b, n with
    | [], [], 0 => simp only [and_self]
    | [], [], k + 1 | x::xs, [], n | [], y::ys, n | x::xs, y::ys, n =>
      simp only [hAdd.doDigits, reduceCtorEq] at h
  · intro h
    simp only [h.left, h.right.left, h.right.right, hAdd.doDigits]

theorem hAdd_eq_zero_iff {base : NatGtOne} {a b : TZNumeral base} :
  a.hAdd b = zero ↔ a = zero ∧ b = zero := by
  simp only [hAdd, OfNat.ofNat, zero, eq_iff_digits_eq, hAdd_do_digits_eq_nil_iff, and_true]

theorem add_eq_zero_iff {base : NatGtOne} {a b : TZNumeral base} :
  a + b = 0 ↔ a = 0 ∧ b = 0 := by
  simp only [HAdd.hAdd, OfNat.ofNat, ofNat_zero_eq_zero]
  exact hAdd_eq_zero_iff

theorem not_equiv_do_digits_nil_hAdd_do_digits_nil_nil_of_ne_zero {base : NatGtOne} {n : Nat} (h : n ≠ 0) :
  ¬ equiv.doDigits base [] (hAdd.doDigits base [] [] n) := by
  induction n using Nat.strongRecOn with
  | _ l ih =>
    if g: l < base.val then
      simp only [hAdd_do_digits_nil_nil_eq h, equiv.doDigits, not_and]
      intro h1
      have h2 : l % base.val = l := (Nat.mod_eq_iff_lt base.val_ne_zero).mpr g
      have h3 : l = 0 := by
        simp only [OfNat.ofNat, FinBase.ofNat, h2, Fin.eq_mk_iff_val_eq, Nat.zero_mod] at h1
        assumption
      exact absurd h3 h
    else
      simp only [hAdd_do_digits_nil_nil_eq h, equiv.doDigits, not_and]
      intro h1
      have h2 : 0 < l := Nat.pos_of_ne_zero h
      have h3 : l / base.val < l := Nat.div_lt_self h2 base.property
      have h4 : l / base.val ≠ 0 := Nat.div_ne_zero_iff.mpr (And.intro base.val_ne_zero (Nat.le_of_not_lt g))
      exact ih (l / base.val) h3 h4

theorem equiv_do_digits_nil_and_eq_zero_of_equiv_do_digits_nil_hAdd_do_digits_nil {base : NatGtOne}
  {a : List base.Fin} {n : Nat} (h : equiv.doDigits base [] (hAdd.doDigits base [] a n)) :
  equiv.doDigits base [] a ∧ n = 0 := by
  induction a generalizing n with
  | nil =>
    if g : n = 0 then
      exact And.intro equiv_do_digits_nil_nil g
    else
      exact absurd h (not_equiv_do_digits_nil_hAdd_do_digits_nil_nil_of_ne_zero g)
  | cons x xs ih =>
    simp only [hAdd.doDigits] at h
    simp only [equiv.doDigits] at ⊢ h
    have h1 : (↑x + n) % base.val = 0 := by
      rw [FinBase.ofNat] at h
      exact Eq.symm (Fin.eq_mk_iff_val_eq.mp (Eq.symm h.left))
    have h2 : equiv.doDigits base [] xs ∧ ((↑x + n) / base.val) = 0 := ih h.right
    have h3 : ↑x + n = 0 := by
      rw [← Nat.mod_add_div (↑x + n) base.val, h1, h2.right, Nat.zero_add, Nat.mul_zero]
    have h4 : x = 0 := Fin.eq_mk_iff_val_eq.mpr (Nat.add_eq_zero_iff.mp h3).left
    exact And.intro (And.intro h4 h2.left) (Nat.add_eq_zero_iff.mp h3).right

theorem equiv_do_digits_nil_of_equiv_do_digits_nil_hAdd_do_digits_nil {base : NatGtOne} {a : List base.Fin}
  (h : equiv.doDigits base [] (hAdd.doDigits base [] a 0)) : equiv.doDigits base [] a :=
  (equiv_do_digits_nil_and_eq_zero_of_equiv_do_digits_nil_hAdd_do_digits_nil h).left

theorem equiv_do_digits_nil_hAdd_do_digits_nil_of_equiv_do_digits_nil {base : NatGtOne} {a : List base.Fin}
  (h: equiv.doDigits base [] a) : equiv.doDigits base [] (hAdd.doDigits base [] a 0) := by
  induction a with
  | nil =>
    have :  hAdd.doDigits base [] [] 0 = [] := hAdd_do_digits_eq_nil_iff.mpr (And.intro rfl (And.intro rfl rfl))
    simp only [this, equiv_do_digits_nil_nil]
  | cons x xs ih =>
    simp only [hAdd.doDigits]
    simp only [equiv.doDigits] at ⊢ h
    simp only [h.left, Nat.add_zero, FinBase.ofNat, OfNat.ofNat, Nat.zero_mod]
    simp only [Fin.toNat_eq_val, Nat.zero_mod, Nat.zero_div, true_and]
    exact ih h.right

theorem equiv_do_digits_nil_hAdd_do_digits_nil_nil_of_eq_zero {base : NatGtOne} {n : Nat} (h : n = 0) :
  equiv.doDigits base [] (hAdd.doDigits base [] [] n) := by
  rw [h]
  exact equiv_do_digits_nil_hAdd_do_digits_nil_of_equiv_do_digits_nil equiv_do_digits_nil_nil

theorem equiv_do_digits_nil_hAdd_do_digits_nil_iff_equiv_do_digits_nil {base : NatGtOne} {a : List base.Fin} {n : Nat}:
  equiv.doDigits base [] (hAdd.doDigits base [] a n) ↔ equiv.doDigits base [] a ∧ n = 0 := by
  constructor
  · exact equiv_do_digits_nil_and_eq_zero_of_equiv_do_digits_nil_hAdd_do_digits_nil
  · intro h
    rw [h.right]
    exact equiv_do_digits_nil_hAdd_do_digits_nil_of_equiv_do_digits_nil h.left

theorem zero_equiv_zero_add_iff_zero_equiv {base : NatGtOne} {a : TZNumeral base} : 0 ≈ (0 + a) ↔ 0 ≈ a := by
  simp only [equiv, HAdd.hAdd, hAdd, OfNat.ofNat, ofNat, prune_nil_zero_eq_zero]
  exact
    Iff.intro
      (fun t ↦ ((@equiv_do_digits_nil_hAdd_do_digits_nil_iff_equiv_do_digits_nil base a.digits 0).mp t).left)
      (fun t ↦ ((@equiv_do_digits_nil_hAdd_do_digits_nil_iff_equiv_do_digits_nil base a.digits 0).mpr (And.intro t rfl)))

theorem equiv_do_digits_nil_hAdd_do_digits_of_equiv_do_digits_nil_and_equiv_do_digits_nil {base : NatGtOne} {a b : List base.Fin}
  (h: equiv.doDigits base [] a ∧ equiv.doDigits base [] b) : equiv.doDigits base [] (hAdd.doDigits base a b 0) := by
  induction a generalizing b with
  | nil => exact equiv_do_digits_nil_hAdd_do_digits_nil_of_equiv_do_digits_nil h.right
  | cons x xs ih =>
    match b with
    | [] =>
      rw [hAdd_do_digits_comm]
      exact equiv_do_digits_nil_hAdd_do_digits_nil_of_equiv_do_digits_nil h.left
    | y::ys =>
      simp only [hAdd.doDigits, equiv.doDigits, Nat.add_zero] at ⊢ h
      have h1 : ↑x + ↑y = (0 : Nat) := by
        simp only [h.left.left, h.right.left, Nat.add_eq_zero_iff, Fin.toNat, Fin.val_eq_zero_iff, and_self]
        rfl
      simp only [h1, FinBase.ofNat, OfNat.ofNat, Nat.zero_div, FinBase.ofNat, Nat.zero_mod, true_and]
      exact ih (And.intro h.left.right h.right.right)

theorem equiv_do_digits_nil_and_equiv_do_digits_nil_and_eq_zero_of_equiv_do_digits_nil_hAdd_do_digits {base : NatGtOne} {a b : List base.Fin} {n : Nat}
  (h : equiv.doDigits base [] (hAdd.doDigits base a b n)) : equiv.doDigits base [] a ∧ equiv.doDigits base [] b ∧ n = 0 := by
  induction a generalizing b n with
  | nil =>
    have : equiv.doDigits base [] b ∧ n = 0 := equiv_do_digits_nil_and_eq_zero_of_equiv_do_digits_nil_hAdd_do_digits_nil h
    exact And.intro equiv_do_digits_nil_nil this
  | cons x xs ih =>
    match b with
    | [] =>
      rw [hAdd_do_digits_comm] at h
      have : equiv.doDigits base [] (x::xs) ∧ n = 0 := equiv_do_digits_nil_and_eq_zero_of_equiv_do_digits_nil_hAdd_do_digits_nil h
      exact And.intro this.left (And.intro  equiv_do_digits_nil_nil this.right)
    | y::ys =>
      simp only [hAdd.doDigits, equiv.doDigits] at ⊢ h
      have h1 : (↑x + ↑y + n) % base.val = 0 := by
        rw [FinBase.ofNat] at h
        exact Eq.symm (Fin.eq_mk_iff_val_eq.mp (Eq.symm h.left))
      have h2 : equiv.doDigits base [] xs ∧ equiv.doDigits base [] ys ∧ ((↑x + ↑y+ n) / base.val) = 0 := ih h.right
      have h3 : ↑x + ↑y + n = 0 := by
        rw [← Nat.mod_add_div (↑x + ↑y + n) base.val, h1, h2.right.right, Nat.zero_add, Nat.mul_zero]
      have h4 : n = 0 := (Nat.add_eq_zero_iff.mp h3).right
      have h5 : x = 0 ∧ y = 0 := by
        rw [h4, Nat.add_zero, Nat.add_eq_zero_iff, Fin.toNat.eq_def, Fin.toNat.eq_def] at h3
        rw [← @Fin.eq_mk_iff_val_eq base.val x 0 base.val_pos, ← @Fin.eq_mk_iff_val_eq base.val y 0 base.val_pos] at h3
        assumption
      have h6 : x = 0 ∧ equiv.doDigits base [] xs := And.intro h5.left h2.left
      have h7 : y = 0 ∧ equiv.doDigits base [] ys := And.intro h5.right h2.right.left
      exact And.intro h6 (And.intro h7 h4)

theorem equiv_do_digits_nil_hAdd_do_digits_iff_equiv_do_digits_nil_and_equiv_do_digits_nil_and_eq_zero {base : NatGtOne} {a b : List base.Fin} {n : Nat}:
  equiv.doDigits base [] (hAdd.doDigits base a b n) ↔ equiv.doDigits base [] a ∧ equiv.doDigits base [] b ∧ n = 0 := by
  constructor
  · exact equiv_do_digits_nil_and_equiv_do_digits_nil_and_eq_zero_of_equiv_do_digits_nil_hAdd_do_digits
  · intro h
    rw [h.right.right]
    exact equiv_do_digits_nil_hAdd_do_digits_of_equiv_do_digits_nil_and_equiv_do_digits_nil (And.intro h.left h.right.left)

theorem zero_equiv_add_iff_zero_equiv_and_zero_equiv {base : NatGtOne} {a b : TZNumeral base} : 0 ≈ (a + b) ↔ 0 ≈ a ∧ 0 ≈ b := by
  simp only [equiv, HAdd.hAdd, hAdd, OfNat.ofNat, ofNat, prune_nil_zero_eq_zero]
  exact
    Iff.intro
      (fun t ↦ let r := equiv_do_digits_nil_hAdd_do_digits_iff_equiv_do_digits_nil_and_equiv_do_digits_nil_and_eq_zero.mp t; And.intro r.left r.right.left)
      (fun t ↦ equiv_do_digits_nil_hAdd_do_digits_iff_equiv_do_digits_nil_and_equiv_do_digits_nil_and_eq_zero.mpr (And.intro t.left (And.intro t.right rfl)))

end Add

section Add_Prune

theorem hAdd_do_digits_nil_eq_prune_do_digits_addAllDigits_do_digits_nil {base : NatGtOne} {a : List base.Fin} {n : Nat} :
  hAdd.doDigits base [] a n = prune.doDigits base (addAllDigits.doDigits base [] a) n := by
  induction a generalizing n with
  | nil =>
    induction n using Nat.strongRecOn with
    | _ l ih =>
      rw [addAllDigits.doDigits.eq_def, hAdd.doDigits.eq_def, prune.doDigits.eq_def]
      if hl : l = 0 then
        rw [hl]
      else
        have h1 : l / base.val < l := Nat.div_lt_self (Nat.zero_lt_of_ne_zero hl) base.property
        have h2 : hAdd.doDigits base [] [] (l / base.val) = prune.doDigits base [] (l / base.val)  := by
          rw [ih (l / base.val) h1, addAllDigits.doDigits.eq_def]
        match l with | k + 1 => simp only [h2]
  | cons y ys ih =>
    simp only [addAllDigits.doDigits, hAdd.doDigits, prune.doDigits, List.cons.injEq, true_and]
    exact ih

theorem hAdd_do_digits_eq_prune_do_digits_addAllDigits_do_digits {base : NatGtOne} {a b : List base.Fin} {n : Nat} :
  hAdd.doDigits base a b n = prune.doDigits base (addAllDigits.doDigits base a b) n := by
  induction a generalizing b n with
  | nil => exact hAdd_do_digits_nil_eq_prune_do_digits_addAllDigits_do_digits_nil
  | cons x xs ih =>
    rw [addAllDigits.doDigits.eq_def, hAdd.doDigits.eq_def, prune.doDigits.eq_def]
    match b with | [] | y::ys  => simp only [List.cons.injEq, true_and]; exact ih

theorem add_eq_prune_addAllDigits {base : NatGtOne} {a b : TZNumeral base} :
  a + b = prune (addAllDigits a b) := by
  simp only [HAdd.hAdd, hAdd, prune, addAllDigits, eq_iff_digits_eq]
  exact hAdd_do_digits_eq_prune_do_digits_addAllDigits_do_digits

end Add_Prune

section NoTrailingZero_Add

theorem hAdd_do_digits_noTrailingZero_of_noTrailingZero_and_noTrailingZero
  {base : NatGtOne} {a b : List base.Fin} {n : Nat} (h : a.noTrailingZero ∧ b.noTrailingZero) :
  (hAdd.doDigits base a b n).noTrailingZero := by
  have : (addAllDigits.doDigits base a b).noTrailingZero :=
    addAllDigits_do_digits_noTrailingZero_of_noTrailingZero_and_noTrailingZero h
  simp only [hAdd_do_digits_eq_prune_do_digits_addAllDigits_do_digits]
  exact prune_do_digits_noTrailingZero_of_noTrailingZero this

theorem add_noTrailingZero_of_noTrailingZero_and_noTrailingZero
  {base : NatGtOne} {a b : TZNumeral base} (h : a.noTrailingZero ∧ b.noTrailingZero) :
  (a + b).noTrailingZero := hAdd_do_digits_noTrailingZero_of_noTrailingZero_and_noTrailingZero h

end NoTrailingZero_Add

section ToNat_Add

theorem prune_do_digits_addAllDigits_do_digits_nil_toNat_eq {base : NatGtOne} {a : List base.Fin} :
  (prune.doDigits base (addAllDigits.doDigits base a []) 0).toNat base = a.toNat base  := by
    simp only [addAllDigits_do_digits_nil_eq_toListNat, prune_do_digits_toListAux_eq]

theorem coe_toNat_add_add_mul_add_div_eq (base : NatGtOne) (x y : base.Fin) :
  CoeOut.coe (@FinBase.ofNat base (↑x + ↑y)) + base.val * ((↑x + ↑y) / base.val)
    = CoeOut.coe x + CoeOut.coe y := by
  calc CoeOut.coe (@FinBase.ofNat base (↑x + ↑y)) + base.val * ((↑x + ↑y) / base.val)
      = (↑x + ↑y) % base.val + base.val * ((↑x + ↑y) / base.val) := by rw [FinBase.coeToNat_ofNat_eq_mod]
    _ = ↑x + ↑y := Nat.mod_add_div (Fin.toNat x + Fin.toNat y) base.val

theorem coe_toNat_add_add_mul_add_div_add_add_eq (base : NatGtOne) (x y : base.Fin) (n m : Nat) :
  CoeOut.coe (@FinBase.ofNat base (↑x + ↑y)) + base.val * ((↑x + ↑y) / base.val + (n + m)) =
  CoeOut.coe x + base.val * n + (CoeOut.coe y + base.val * m) := by
  calc CoeOut.coe (@FinBase.ofNat base (↑x + ↑y)) + base.val * ((↑x + ↑y) / base.val + (n + m))
      = CoeOut.coe (@FinBase.ofNat base (↑x + ↑y)) + (base.val * ((↑x + ↑y) / base.val) + base.val * (n + m)) := by
          rw [Nat.left_distrib base.val ((↑x + ↑y) / base.val) (n + m)]
    _ = CoeOut.coe (@FinBase.ofNat base (↑x + ↑y)) + base.val * ((↑x + ↑y) / base.val) + base.val * (n + m) := by
          rw [← Nat.add_assoc (CoeOut.coe (@FinBase.ofNat base (↑x + ↑y)))
              (base.val * ((↑x + ↑y) / base.val)) (base.val * (n + m))]
    _ = CoeOut.coe x + CoeOut.coe y + base.val * (n + m) := by rw [coe_toNat_add_add_mul_add_div_eq]
    _ = CoeOut.coe x + CoeOut.coe y + (base.val * n + base.val * m) := by rw [Nat.mul_add base.val n m]
    _ = CoeOut.coe x + CoeOut.coe y + base.val * n + base.val * m := by
        rw [← Nat.add_assoc (CoeOut.coe x + CoeOut.coe y) (base.val * n) (base.val * m)]
    _ = CoeOut.coe x + (base.val * n + CoeOut.coe y) + base.val * m := by
        rw [Nat.add_assoc (CoeOut.coe x) (CoeOut.coe y) (base.val * n),
            Nat.add_comm (CoeOut.coe y) (base.val * n)]
    _ = CoeOut.coe x + base.val * n + CoeOut.coe y + base.val * m := by
        rw [← Nat.add_assoc (CoeOut.coe x) (base.val * n) (CoeOut.coe y)]
    _ = CoeOut.coe x + base.val * n + (CoeOut.coe y + base.val * m) := by
        rw [Nat.add_assoc (CoeOut.coe x + base.val * n) (CoeOut.coe y) (base.val * m)]

theorem prune_do_digits_addAllDigits_do_digits_toNat_eq {base : NatGtOne} {a b : List base.Fin} :
  (prune.doDigits base (addAllDigits.doDigits base a b) 0).toNat base = a.toNat base + b.toNat base := by
    induction a generalizing b with
    | nil =>
      simp only [List.toNat_nil_eq, Nat.zero_add, addAllDigits_do_digits_comm]
      exact prune_do_digits_addAllDigits_do_digits_nil_toNat_eq
    | cons x xs ih =>
      match b with
      | [] => exact prune_do_digits_addAllDigits_do_digits_nil_toNat_eq
      | y::ys =>
        simp only [addAllDigits_do_digits_cons_cons_eq, prune.doDigits, Nat.add_zero, List.cons_toNat_eq]
        rw [prune_do_digits_toNat_eq, ih]
        exact coe_toNat_add_add_mul_add_div_add_add_eq base x y (xs.toNat base) (ys.toNat base)

theorem toNat_do_digits_hAdd_do_digits_distrib {base : NatGtOne} {a b : List base.Fin} :
  (hAdd.doDigits base a b 0).toNat base = a.toNat base + b.toNat base := by
    rw [hAdd_do_digits_eq_prune_do_digits_addAllDigits_do_digits, prune_do_digits_toNat_eq, Nat.zero_add]
    exact prune_do_digits_addAllDigits_do_digits_toNat_eq

theorem add_toNat_distrib {base : NatGtOne} {a b : TZNumeral base} :
  (a + b).toNat  = a.toNat + b.toNat := toNat_do_digits_hAdd_do_digits_distrib

end ToNat_Add

end TZNumeral

namespace Numeral

section Add

def hAdd {base : NatGtOne} (n m : Numeral base) : Numeral base where
  toTZNumeral := n.toTZNumeral + m.toTZNumeral
  noTZ := by
    have : n.noTrailingZero ∧ m.noTrailingZero := (And.intro n.noTZ m.noTZ)
    exact TZNumeral.add_noTrailingZero_of_noTrailingZero_and_noTrailingZero this

instance {base : NatGtOne} : HAdd (Numeral base) (Numeral base) (Numeral base) := ⟨hAdd⟩

theorem add_comm {base : NatGtOne} {a b : Numeral base} :
  a + b = b + a := by
  simp only [HAdd.hAdd, hAdd, eq_iff_toTZNumeral_eq]
  exact TZNumeral.add_comm

theorem add_eq_zero_iff {base : NatGtOne} {a b : Numeral base} :
  a + b = 0 ↔ a = 0 ∧ b = 0 := by
  simp only [HAdd.hAdd, hAdd, eq_iff_toTZNumeral_eq]
  simp only [OfNat.ofNat, TZNumeral.ofNat_zero_eq_zero]
  exact TZNumeral.hAdd_eq_zero_iff

theorem add_toNat_distrib {base : NatGtOne} {a b : Numeral base} :
  (a + b).toNat  = a.toNat + b.toNat := by
  simp only [HAdd.hAdd, hAdd]
  exact TZNumeral.add_toNat_distrib

end Add

end Numeral
