/-
Copyright (c) 2025, 2026 Dr. Stefan Kusterer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Stefan Kusterer
-/

import Numerals.Basic
import Numerals.Equiv

namespace TZNumeral

section Tonz

/--
returns `n::a` if no additional trailing zero is created by using `n` as first digit, otherwise
`[] = a` is returned
-/
def tonz {base : NatGtOne} (n : base.Fin) : List base.Fin → List base.Fin
  | [] => if n = 0 then [] else [n]
  | x::xs => n::x::xs

theorem tonz_zero_nil_eq {base : NatGtOne} : @tonz base 0 [] = [] := by
  simp only [tonz, reduceIte]

theorem tonz_succ_nil_eq {base : NatGtOne} {n : base.Fin} (h : n ≠ 0) :
  tonz n [] = [n] := by
  simp only [tonz, h, reduceIte]

theorem tonz_cons_eq {base : NatGtOne} {n x : base.Fin} {xs : List base.Fin} : tonz n (x::xs) = n::x::xs := by
  simp only [tonz]

theorem equiv_do_digits_tonz_cons {base : NatGtOne} {n : base.Fin} {a : List base.Fin} :
  equiv.doDigits base (tonz n a) (n::a) := by
  match a with
  | [] =>
    if g : n = 0 then
      simp only [g, tonz_zero_nil_eq, equiv_do_digits_nil_iff, List.all, BEq.rfl, Bool.and_self]
    else
      simp only [tonz, g, reduceIte, equiv_do_digits_refl]
  | x::xs =>
    simp only [tonz, equiv_do_digits_refl]

theorem equiv_do_digits_tonz_nil_tonz_of_equiv_do_digits_nil {base : NatGtOne} {n : base.Fin} {a : List base.Fin}
  (h : equiv.doDigits base [] a) : equiv.doDigits base (tonz n []) (tonz n a) := by
  match a with
  | [] => exact equiv_do_digits_refl
  | x::xs =>
    if g : n = 0 then
      simp only [tonz_cons_eq, g, tonz_zero_nil_eq]
      rw [equiv_do_digits_nil_iff, List.all_cons]
      rw [equiv_do_digits_nil_iff] at h
      simp only [h, BEq.rfl, Bool.and_self]
    else
      simp only [tonz, g, reduceIte]
      simp only [equiv_do_digits_cons_cons_iff, true_and]
      assumption

theorem equiv_do_digits_tonz_tonz_of_equiv_do_digits {base : NatGtOne} {n : base.Fin} {a b : List base.Fin}
  (h : equiv.doDigits base a b) : equiv.doDigits base (tonz n a) (tonz n b) := by
  match a, b with
  | [], _ => exact equiv_do_digits_tonz_nil_tonz_of_equiv_do_digits_nil h
  | _, [] =>
    rw [equiv_do_digits_iff_equiv_do_digits] at ⊢ h
    exact equiv_do_digits_tonz_nil_tonz_of_equiv_do_digits_nil h
  | x::xs, y::ys =>
    rw [tonz_cons_eq, tonz_cons_eq, equiv_do_digits_cons_cons_iff]
    exact And.intro rfl h

theorem equiv_do_digits_tonz_singleton_of_equiv_do_digits_nil {base : NatGtOne} {n : base.Fin} {a : List base.Fin}
  (h : equiv.doDigits base a []) : equiv.doDigits base (tonz n a) [n] := by
  match a with
  | [] =>
    if g : n = 0 then
      simp only [g, tonz_zero_nil_eq, equiv_do_digits_nil_iff, List.all, BEq.refl, Bool.true_and]
    else
      simp only [tonz_succ_nil_eq g, equiv_do_digits_refl]
  | x::xs =>
    simp only [tonz_cons_eq]
    exact equiv_do_digits_cons_cons_iff.mpr (And.intro rfl h)

theorem equiv_do_digits_tonz_cons_of_equiv_do_digits {base : NatGtOne} {n : base.Fin} {a b : List base.Fin}
  (h : equiv.doDigits base a b) : equiv.doDigits base (tonz n a) (n::b) := by
  match a, b with
  | _, [] => exact equiv_do_digits_tonz_singleton_of_equiv_do_digits_nil h
  | [], _ =>
    if g : n = 0 then
      simp only [g, tonz_zero_nil_eq]
      rw [equiv_do_digits_nil_iff] at ⊢ h
      simp only [List.all_cons, BEq.refl, Bool.true_and]
      assumption
    else
      simp only [tonz_succ_nil_eq g, equiv_do_digits_cons_cons_iff, true_and]
      assumption
  | x::xs, y::ys =>
    simp only [tonz_cons_eq]
    rw [equiv_do_digits_cons_cons_iff]
    exact And.intro rfl h

theorem tonz_noTrailingZero_of {base : NatGtOne} {n : base.Fin} {a : List base.Fin}
  (ha :a.noTrailingZero) : (tonz n a).noTrailingZero := by
  unfold tonz
  match a with
  | [] =>
    if g : n = 0 then
      simp only [g, reduceIte]
      assumption
    else
      simp only [g, reduceIte]
      exact noTrailingZero_singleton_of g
  | x::xs =>
    simp only
    have : x::xs = [] → n ≠ 0 := fun t : x::xs = [] => absurd t (List.cons_ne_nil x xs)
    exact List.cons_noTrailingZero_of (And.intro ha this)

end Tonz

section DiscardTZ

def discardTZ {base : NatGtOne} (n : TZNumeral base) : TZNumeral base :=
  ⟨doDigits base n.digits⟩ where
  doDigits (base : NatGtOne) : List base.Fin → List base.Fin
  | [] => []
  | x::xs => tonz x (doDigits base xs)

theorem discardTZ_do_digits_nil_eq_nil {base : NatGtOne} : discardTZ.doDigits base [] = [] := by
  unfold discardTZ.doDigits
  rfl

theorem discardTZ_zero_eq_zero {base : NatGtOne} : @discardTZ base zero = zero := by
  simp only [discardTZ, discardTZ_do_digits_nil_eq_nil]

theorem discardTZ_do_digits_noTrailingZero {base : NatGtOne} {l : List base.Fin} :
  (discardTZ.doDigits base l).noTrailingZero := by
  induction l with
  | nil => simp only [discardTZ_do_digits_nil_eq_nil]; exact List.nil_noTrailingZero
  | cons x xy ih =>
    simp only [discardTZ.doDigits]
    exact tonz_noTrailingZero_of ih

theorem discardTZ_noTrailingZero {base : NatGtOne} {n : TZNumeral base} :
  n.discardTZ.noTrailingZero := by
  unfold noTrailingZero discardTZ
  exact discardTZ_do_digits_noTrailingZero

theorem equiv_do_digits_discardTZ_do_digits {base : NatGtOne} {l : List base.Fin} :
  equiv.doDigits base (discardTZ.doDigits base l) l := by
  induction l with
  | nil => simp only [discardTZ.doDigits, equiv_do_digits_refl]
  | cons x xs ih =>
    simp only [discardTZ.doDigits]
    exact equiv_do_digits_tonz_cons_of_equiv_do_digits ih

theorem discardTZ_equiv {base : NatGtOne} {n : TZNumeral base} :
  n.discardTZ ≈ n := by
  unfold discardTZ
  exact equiv_do_digits_discardTZ_do_digits

end DiscardTZ

namespace TZNumeral
