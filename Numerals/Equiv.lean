/-
Copyright (c) 2025, 2026 Dr. Stefan Kusterer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Stefan Kusterer
-/

import Numerals.Basic

namespace TZNumeral

section Equivalence

def equiv {base : NatGtOne} (a b : TZNumeral base) : Prop :=
  doDigits base a.digits b.digits where
  doDigits (base : NatGtOne) : List base.Fin → List base.Fin → Prop
  | [], [] => True
  | x::xs, [] => x = 0 ∧ doDigits base xs []
  | [], y::ys => y = 0 ∧ doDigits base [] ys
  | x::xs, y::ys => x = y ∧ doDigits base xs ys

instance instHasEquiv {base : NatGtOne} : HasEquiv (TZNumeral base) := ⟨equiv⟩

theorem equiv_iff_equiv_do_digits_digits {base : NatGtOne} {a b : TZNumeral base} :
  a ≈ b ↔ equiv.doDigits base a.digits b.digits := by simp only [equiv]

theorem equiv_do_digits_cons_cons_iff {base : NatGtOne} {x y : Fin base.val} {xs ys : List base.Fin} :
  equiv.doDigits base (x::xs) (y::ys) ↔ x = y ∧ equiv.doDigits base xs ys := by
  simp only [equiv.doDigits]

theorem cons_equiv_cons_iff {base : NatGtOne} {x y : Fin base.val} {xs ys : TZNumeral base} :
  cons x xs ≈ cons y ys ↔ x = y ∧ xs ≈ ys := by
  simp only [equiv, cons]
  exact equiv_do_digits_cons_cons_iff

theorem equiv_do_digits_nil_iff {base : NatGtOne} {a : List base.Fin} :
  equiv.doDigits base [] a ↔ a.all (· == 0) := by
  induction a with
  | nil =>
    simp only [List.all_nil, equiv.doDigits]
  | cons x xs ih =>
    simp only [equiv.doDigits, List.all_cons, Bool.and_eq_true, ih, beq_iff_eq]

theorem equiv_zero_iff {base : NatGtOne} {a : TZNumeral base} : 0 ≈ a ↔ a.digits.all (· == 0) := by
  simp only [equiv, ← zero_eq_zero]
  exact equiv_do_digits_nil_iff

theorem equiv_do_digits_nil_nil {base : NatGtOne} : equiv.doDigits base [] [] :=
  equiv_do_digits_nil_iff.mpr (List.all_nil)

theorem equiv_zero_zero {base : NatGtOne} : @zero base ≈ @zero base:=
  equiv_do_digits_nil_nil

theorem ne_zero_of_not_zero_equiv {base : NatGtOne} {a : TZNumeral base} (h : ¬ 0 ≈ a) : a ≠ 0 := by
  intro hc
  have : a.digits.all (· == 0) := by rw [hc]; exact List.all_nil
  exact absurd (equiv_zero_iff.mpr this) h

theorem equiv_do_digits_cons_nil_iff {base : NatGtOne} {x : Fin base.val} {xs : List base.Fin} :
  equiv.doDigits base (x::xs) [] ↔ x = 0 ∧ equiv.doDigits base xs [] := by
  simp only [equiv.doDigits]

theorem cons_equiv_zero_iff {base : NatGtOne} {x : Fin base.val} {xs : TZNumeral base} :
  cons x xs ≈ 0 ↔ x = 0 ∧ xs ≈ 0 := equiv_do_digits_cons_nil_iff

theorem equiv_do_digits_refl {base : NatGtOne} {a : List base.Fin} : equiv.doDigits base a a := by
  induction a  with
  | nil =>
    simp only [equiv.doDigits]
  | cons x xs ih =>
    simp only [equiv.doDigits, ih, true_and]

theorem equiv_refl {base : NatGtOne} {a : TZNumeral base} : a ≈ a := by
  exact equiv_do_digits_refl

theorem equiv_do_digits_symm {base : NatGtOne} {a b : List base.Fin}
  (hab : equiv.doDigits base a b) : equiv.doDigits base b a := by
  induction a generalizing b with
  | nil =>
    induction b with
    | nil => exact hab
    | cons y ys ihy =>
      unfold equiv.doDigits at ⊢ hab
      exact And.intro hab.left (ihy hab.right)
  | cons x xs ihx =>
    match b with
    | [] | y::ys =>
      unfold equiv.doDigits at ⊢ hab
      rw [hab.left]
      exact And.intro rfl (ihx hab.right)

theorem equiv_do_digits_iff_equiv_do_digits {base : NatGtOne} {a b : List base.Fin} :
  equiv.doDigits base a b ↔ equiv.doDigits base b a :=
  Iff.intro equiv_do_digits_symm equiv_do_digits_symm

theorem equiv_symm {base : NatGtOne} {a b : TZNumeral base} (hab : a ≈ b) : b ≈ a := by
  exact equiv_do_digits_symm hab

theorem equiv_iff_equiv {base : NatGtOne} {a b : TZNumeral base} : a ≈ b ↔ b ≈ a :=
  Iff.intro equiv_symm equiv_symm

theorem equiv_do_digits_trans_nil {base : NatGtOne} {a b : List base.Fin}
  (ha : equiv.doDigits base [] a) (hab : equiv.doDigits base a b) : equiv.doDigits base [] b := by
  induction a generalizing b with
  | nil => exact hab
  | cons x xs ih =>
    unfold equiv.doDigits at ha hab
    match b with
    | [] =>
      simp only at hab
      exact ih ha.right hab.right
    | z::zs =>
      unfold equiv.doDigits
      simp only at ⊢ hab
      have : z = 0 := by rw [ha.left] at hab; exact (Eq.symm hab.left)
      exact And.intro this (ih ha.right hab.right)

theorem equiv_do_digits_trans {base : NatGtOne} {a b c : List base.Fin}
  (hab : equiv.doDigits base a b) (hbc : equiv.doDigits base b c) : equiv.doDigits base a c := by
  induction a generalizing b c with
  | nil => exact equiv_do_digits_trans_nil hab hbc
  | cons x xs ihx =>
    unfold equiv.doDigits at ⊢ hab hbc
    match b, c with
    | [], [] => simp only at ⊢ hab hbc; exact hab
    | y::ys, [] =>
      simp only at ⊢ hab hbc
      rw [hbc.left] at hab
      exact And.intro hab.left (ihx hab.right hbc.right)
    | [], z::zs =>
      simp only at ⊢ hab hbc
      rw [hab.left, hbc.left]
      exact And.intro rfl (ihx hab.right hbc.right)
    | y::ys, z::zs =>
      simp only at ⊢ hab hbc
      rw [hab.left, ← hbc.left]
      exact And.intro rfl (ihx hab.right hbc.right)

theorem equiv_trans {base : NatGtOne} {a b c : TZNumeral base}
  (hab : a ≈ b) (hbc : b ≈ c) : a ≈ c := by
  exact equiv_do_digits_trans hab hbc

theorem equivalence {base: NatGtOne} :
  Equivalence (equiv : (TZNumeral base) → (TZNumeral base) → Prop) :=
  ⟨
    by unfold equiv; exact fun _ ↦ equiv_refl,
    by unfold equiv; intro a b hab; exact equiv_symm hab,
    by unfold equiv; intro a b c hab hbc; exact equiv_trans hab hbc
  ⟩

theorem not_equiv_do_digits_of_not_equiv_do_digits {base : NatGtOne} {a b : List base.Fin}
  (h : ¬ equiv.doDigits base a b) : ¬ equiv.doDigits base b a := by
  intro h1
  have : equiv.doDigits base a b := equiv_do_digits_symm h1
  contradiction

theorem not_equiv_of_not_equiv {base : NatGtOne} {a b : TZNumeral base}
  (h : ¬ a ≈ b) : ¬ b ≈ a := not_equiv_do_digits_of_not_equiv_do_digits h

theorem not_equiv_do_digits_of_equiv_do_digits_of_not_equiv_do_digits {base : NatGtOne} {a b c : List base.Fin}
  (hab : equiv.doDigits base a b) (hbc : ¬ equiv.doDigits base b c) : ¬ equiv.doDigits base a c := by
  intro hac
  have : equiv.doDigits base b c := equiv_do_digits_trans (equiv_do_digits_symm hab) hac
  contradiction

theorem not_equiv_of_equiv_of_not_equiv {base : NatGtOne} {a b c : TZNumeral base}
  (hab : a ≈ b) (hbc : ¬ b ≈ c) : ¬ a ≈ c := not_equiv_do_digits_of_equiv_do_digits_of_not_equiv_do_digits hab hbc

theorem not_equiv_do_digits_of_not_equiv_do_digits_of_equiv_do_digits {base : NatGtOne} {a b c : List base.Fin}
  (hab : ¬ equiv.doDigits base a b) (hbc : equiv.doDigits base b c) : ¬ equiv.doDigits base a c := by
  intro hac
  have : equiv.doDigits base a b := equiv_do_digits_trans hac (equiv_do_digits_symm hbc)
  contradiction

theorem not_equiv_of_not_equiv_of_equiv {base : NatGtOne} {a b c : TZNumeral base}
  (hab : ¬ a ≈ b) (hbc : b ≈ c) : ¬ a ≈ c := not_equiv_do_digits_of_not_equiv_do_digits_of_equiv_do_digits hab hbc

def decEquiv_do_digits_zero {base : NatGtOne} (a : List base.Fin) :  Decidable (equiv.doDigits base [] a) :=
  if g : a.all (· == 0) then
    have : equiv.doDigits base [] a := equiv_zero_iff.mpr g
    isTrue this
  else
    have : ¬ equiv.doDigits base [] a := (Classical.iff_iff_not_iff_not.mp equiv_zero_iff).mpr g
    isFalse this

def decEquiv_do_digits {base : NatGtOne} (a b : List base.Fin) : Decidable (equiv.doDigits base a b) :=
  match a, b with
  | [], [] => isTrue (equiv_do_digits_refl)
  | [], y::ys => decEquiv_do_digits_zero (y::ys)
  | x::xs, [] =>
    match decEquiv_do_digits_zero (x::xs) with
    | isTrue p => isTrue (equiv_do_digits_symm p)
    | isFalse p =>
      have : ¬ equiv.doDigits base (x::xs) [] := (Classical.iff_iff_not_iff_not.mp equiv_do_digits_iff_equiv_do_digits).mp p
      isFalse this
  | x::xs, y::ys =>
    if g : x = y then
      match decEquiv_do_digits xs ys with
      | isTrue p =>
        have : equiv.doDigits base (x::xs) (y::ys) := equiv_do_digits_cons_cons_iff.mpr (And.intro g p)
        isTrue this
      | isFalse p =>
        have h1 : ¬ (x = y ∧ equiv.doDigits base xs ys) := Classical.not_and_iff_not_or_not.mpr (.inr p)
        have h2 : ¬ equiv.doDigits base (x::xs) (y::ys) :=
          (Classical.iff_iff_not_iff_not.mp equiv_do_digits_cons_cons_iff).mpr h1
        isFalse h2
    else
      have h1 : ¬ (x = y ∧ equiv.doDigits base xs ys) := Classical.not_and_iff_not_or_not.mpr (.inl g)
      have h2 : ¬ equiv.doDigits base (x::xs) (y::ys) :=
        (Classical.iff_iff_not_iff_not.mp equiv_do_digits_cons_cons_iff).mpr h1
      isFalse h2

instance instDecEquivHelper (base : NatGtOne) (a b : List base.Fin) : Decidable (equiv.doDigits base a b) :=
  decEquiv_do_digits a b

def decEquiv {base : NatGtOne} (a b : TZNumeral base) : Decidable (a ≈ b) :=
  decEquiv_do_digits a.digits b.digits

instance instDecEquiv {base : NatGtOne} (a b : TZNumeral base) : Decidable (a ≈ b) := decEquiv a b

end Equivalence

section Equiv_NoTrailingZero

theorem eq_nil_of_equiv_do_digits_nil_of_noTrailingZero {base : NatGtOne} {a : List base.Fin}
  (he : equiv.doDigits base [] a) (hn : a.noTrailingZero) : a = [] := by
  match g : a with
  | [] => rfl
  | x::xs =>
    have h1 : x::xs ≠ [] := List.cons_ne_nil x xs
    have h2 : (x::xs).all (· = 0) := equiv_do_digits_nil_iff.mp he
    have h3 : (x::xs).getLast h1 = 0 :=
      beq_iff_eq.mp (List.getLast_true_of_all_true_of_ne_nil (x::xs) (· == 0) h2 h1)
    have h5 : (x::xs).getLast h1 ≠ 0 := by
      unfold List.noTrailingZero at hn
      exact hn h1
    contradiction

theorem eq_zero_of_equiv_zero_of_noTrailingZero {base : NatGtOne} {a : TZNumeral base}
  (he : 0 ≈ a) (hn : noTrailingZero a) : a = 0 := by
  simp only [OfNat.ofNat, Zero.zero, zero, noTrailingZero, equiv, eq_iff_digits_eq] at ⊢ he hn
  exact eq_nil_of_equiv_do_digits_nil_of_noTrailingZero he hn

theorem eq_of_equiv_do_digits_of_noTrailingZero {base : NatGtOne} {a b : List base.Fin} (he : equiv.doDigits base a b)
  (hna : a.noTrailingZero) (hnb : b.noTrailingZero) : a = b := by
  induction a generalizing b with
  | nil => exact Eq.symm (eq_nil_of_equiv_do_digits_nil_of_noTrailingZero he hnb)
  | cons x xs ih =>
    match gb : b with
    | [] => exact eq_nil_of_equiv_do_digits_nil_of_noTrailingZero (equiv_do_digits_symm he) hna
    | y::ys =>
      have h1 : x = y ∧ equiv.doDigits base xs ys := equiv_do_digits_cons_cons_iff.mp he
      have h2 : xs.noTrailingZero ∧ (xs = [] → x ≠ 0) := List.tail_noTrailingZero_and_of hna
      have h3 : ys.noTrailingZero ∧ (ys = [] → y ≠ 0) := List.tail_noTrailingZero_and_of hnb
      exact List.cons_eq_cons.mpr (And.intro h1.left (ih h1.right h2.left h3.left))

theorem eq_of_equiv_of_noTrailingZero {base : NatGtOne} {a b : TZNumeral base} (he : a ≈ b)
  (hna : noTrailingZero a) (hnb : noTrailingZero b) : a = b :=
  (eq_iff_digits_eq a b).mpr (eq_of_equiv_do_digits_of_noTrailingZero he hna hnb)

end Equiv_NoTrailingZero

section ToNat_Equiv

theorem toNat_eq_zero_of_equiv_do_digits_nil {base : NatGtOne} {a : List base.Fin}
  (h: equiv.doDigits base [] a) : a.toNat base = 0 := by
  induction a with
  | nil => exact List.toNat_nil_eq
  | cons x xs ih =>
    simp only [equiv_do_digits_nil_iff, List.all_cons, Bool.and_eq_true] at h
    have h1 : x = 0 := beq_iff_eq.mp h.left
    have h2 : xs.toNat base = 0 := ih (equiv_do_digits_nil_iff.mpr h.right)
    simp only [List.cons_toNat_eq, h1, CoeOut.coe, h2, Nat.mul_zero,  Nat.add_zero]
    rfl

theorem toNat_eq_zero_of_zero_equiv {base : NatGtOne} {a : TZNumeral base} (h: 0 ≈ a) :
  a.toNat = 0 := toNat_eq_zero_of_equiv_do_digits_nil h

theorem toNat_eq_of_equiv_do_digits {base : NatGtOne} {a b : List base.Fin} (h: equiv.doDigits base a b) :
  a.toNat base = b.toNat base := by
  induction a generalizing b with
  | nil =>
    simp only [List.toNat_nil_eq]
    exact Eq.symm (toNat_eq_zero_of_equiv_do_digits_nil h)
  | cons x xs ih =>
    match b with
    | [] =>
      simp only [List.toNat_nil_eq]
      exact toNat_eq_zero_of_equiv_do_digits_nil (equiv_symm h)
    | y::ys =>
      simp only [equiv_do_digits_cons_cons_iff] at h
      rw [List.cons_toNat_eq, List.cons_toNat_eq]
      simp only [h.left, ih h.right]

theorem toNat_eq_of_equiv {base : NatGtOne} {a b : TZNumeral base} (h: a ≈ b) :
  a.toNat = b.toNat := toNat_eq_of_equiv_do_digits h

theorem equiv_do_digits_nil_of_toNat_eq_zero {base : NatGtOne} {a : List base.Fin}
  (h: a.toNat base = 0) : equiv.doDigits base [] a := by
  induction a with
  | nil => exact equiv_do_digits_refl
  | cons x xs ih =>
    simp only [List.cons_toNat_eq] at h
    have h1 : x = 0 := Fin.eq_of_val_eq (Nat.eq_zero_of_add_eq_zero_right h)
    have h2 : base.val = 0 ∨ xs.toNat base = 0 :=
      Nat.zero_eq_mul.mp (Eq.symm (Nat.eq_zero_of_add_eq_zero_left h))
    have h3 : xs.toNat base = 0 := by
      cases h2 with
      | inl h2l => exact absurd h2l base.val_ne_zero
      | inr h2r => exact h2r
    have h4 : equiv.doDigits base [] xs := ih h3
    have h5 : (xs.all fun x ↦ x == 0) = true := equiv_do_digits_nil_iff.mp h4
    simp only [equiv_do_digits_nil_iff, List.all_cons, Bool.and_eq_true]
    exact And.intro (beq_iff_eq.mpr h1) h5

theorem equiv_zero_of_toNat_eq_zero {base : NatGtOne} {a : TZNumeral base} (h: a.toNat = 0) :
  0 ≈ a := equiv_do_digits_nil_of_toNat_eq_zero h

theorem equiv_do_digits_of_toNat_do_digits_eq {base : NatGtOne} {a b : List base.Fin} (h: a.toNat base = b.toNat base) :
  equiv.doDigits base a b := by
  induction a generalizing b with
  | nil => rw [List.toNat_nil_eq] at h; exact equiv_do_digits_nil_of_toNat_eq_zero (Eq.symm h)
  | cons x xs ih =>
    match g: b with
    | [] =>
      rw [List.toNat_nil_eq] at h
      exact equiv_do_digits_symm (equiv_do_digits_nil_of_toNat_eq_zero h)
    | y::ys =>
      simp only [List.cons_toNat_eq] at h
      simp only [equiv_do_digits_cons_cons_iff]
      have : x.val = y.val ∧ xs.toNat base = ys.toNat base :=
        (Nat.add_mul_eq_iff_eq_and_eq_of (Fin.isLt x) (Fin.isLt y)).mp h
      exact And.intro (Fin.eq_of_val_eq this.left) (ih this.right)

theorem equiv_of_toNat_eq {base : NatGtOne} {a b : TZNumeral base}
  (h: a.toNat = b.toNat) : a ≈ b := equiv_do_digits_of_toNat_do_digits_eq h

theorem equiv_do_digits_iff_toNat_do_digits_eq {base : NatGtOne} {a b : List base.Fin} :
  equiv.doDigits base a b ↔ a.toNat base = b.toNat base :=
  Iff.intro toNat_eq_of_equiv_do_digits equiv_do_digits_of_toNat_do_digits_eq

theorem equiv_iff_toNat_eq {base : NatGtOne} {a b : TZNumeral base} :
  a ≈ b ↔ a.toNat = b.toNat := equiv_do_digits_iff_toNat_do_digits_eq

end ToNat_Equiv

end TZNumeral

namespace Numeral

def equiv {base : NatGtOne} (a b : Numeral base) : Prop := a.toTZNumeral ≈ b.toTZNumeral

instance instHasEquiv {base : NatGtOne} : HasEquiv (Numeral base) := ⟨equiv⟩

theorem eq_zero_of_zero_equiv {base : NatGtOne} {a : Numeral base} (h : 0 ≈ a) : a = 0 := by
  have : a.toTZNumeral = 0 := TZNumeral.eq_zero_of_equiv_zero_of_noTrailingZero h a.noTZ
  exact (eq_iff_toTZNumeral_eq a 0).mpr this

theorem eq_of_equiv {base : NatGtOne} {a b : Numeral base} (h : a ≈ b) : a = b :=
  (eq_iff_toTZNumeral_eq a b).mpr (TZNumeral.eq_of_equiv_of_noTrailingZero h a.noTZ b.noTZ)

theorem eq_iff_equiv {base : NatGtOne} {a b : Numeral base} : a = b ↔ a ≈ b := by
  constructor
  · intro h
    rw [h]
    exact TZNumeral.equiv_refl
  · intro h
    exact eq_of_equiv h

theorem eq_iff_toNat_eq {base : NatGtOne} {a b : Numeral base} : a = b ↔ a.toNat = b.toNat :=
  Iff.trans eq_iff_equiv TZNumeral.equiv_iff_toNat_eq

end Numeral
