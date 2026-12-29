/-
Copyright (c) 2025, 2026 Dr. Stefan Kusterer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Stefan Kusterer
-/

import Numerals.Extra
import Numerals.Basic
import Numerals.Orders

namespace TZNumeral

def hSub {base : NatGtOne} (a b : TZNumeral base) : TZNumeral base where
  digits := if a ≤ b then [] else doDigits base a.digits b.digits 0 where
    doDigits (base : NatGtOne) (a b : List base.Fin) (n : Nat) : List base.Fin :=
      let rec doDigit (base : NatGtOne) (x : base.Fin) (xs ys : List base.Fin) (n : Nat) : List base.Fin :=
        if g : n % base.val ≤ x.val then
          have : x.val - n % base.val < base.val := Nat.sub_lt_of_lt x.isLt
          ⟨x.val - n % base.val, this⟩ :: (doDigits base xs ys (n / base.val))
        else
          have : base.val + x.val - n % base.val < base.val := Nat.add_sub_lt_of_not_le base.val_pos g
          ⟨base.val + x.val - n % base.val, this⟩ :: (doDigits base xs ys (n / base.val + 1))
      match a, b with
      | [], _ => []
      | x::xs, [] => doDigit base x xs [] n
      | x::xs, y::ys => doDigit base x xs ys (y.val + n)

instance {base : NatGtOne} : HSub (TZNumeral base) (TZNumeral base) (TZNumeral base) := ⟨hSub⟩
instance {base : NatGtOne} : HSub (Numeral base) (Numeral base) (TZNumeral base) := ⟨fun n ↦ fun m ↦ n.hSub m⟩
instance {base : NatGtOne} : HSub (TZNumeral base) (Numeral base) (TZNumeral base) := ⟨fun n ↦ fun m ↦ n.hSub m⟩
instance {base : NatGtOne} : HSub (Numeral base) (TZNumeral base) (TZNumeral base) := ⟨fun n ↦ fun m ↦ n.hSub m⟩

theorem hSub_do_digits_nil_zero_eq {base : NatGtOne} {a : List base.Fin} :
  hSub.doDigits base a [] 0 = a := by
    induction a with
    | nil => rw [hSub.doDigits.eq_def]
    | cons x xs ih =>
      unfold hSub.doDigits hSub.doDigits.doDigit
      simp only [Nat.zero_mod, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
      simp only [Fin.eta, Nat.zero_div, List.cons.injEq, true_and]
      exact ih

theorem nil_hSub_do_digits_eq_nil {base : NatGtOne} {a : List base.Fin} {n : Nat} :
  hSub.doDigits base [] a n = [] := by
    unfold hSub.doDigits
    rfl

theorem sub_zero_eq_of_not_zero_equiv {base : NatGtOne} {a : TZNumeral base} (h : ¬ 0 ≈ a) :
  a - 0 = a := by
    simp only [HSub.hSub, hSub, le_zero_iff_equiv_zero, h, reduceIte, eq_iff_digits_eq]
    exact hSub_do_digits_nil_zero_eq

theorem zero_sub_eq_zero {base : NatGtOne} {a : TZNumeral base} :
  0 - a = 0 := by
    simp only [HSub.hSub, hSub, zero_le, reduceIte]
    rfl

theorem sub_zero_eq_zero_of_zero_equiv {base : NatGtOne} {a : TZNumeral base} (h : 0 ≈ a) :
  a - 0 = 0 := by
    simp only [HSub.hSub, hSub, le_zero_iff_equiv_zero, h, reduceIte]
    simp only [OfNat.ofNat, Zero.zero]

theorem sub_zero_equiv {base : NatGtOne} {a : TZNumeral base} :
  a - 0 ≈ a := by
    if g : 0 ≈ a then
      simp only [sub_zero_eq_zero_of_zero_equiv g]
      exact g
    else
      simp only [sub_zero_eq_of_not_zero_equiv g]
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
    have h3 : a - 0 ≠ a := by rw [sub_zero_eq_zero_of_zero_equiv h1]; exact h2
    exact Exists.intro a h3

theorem sub_eq_zero_of_le {base : NatGtOne} {a b : TZNumeral base} (h: a ≤ b) :
  a - b = 0 := by
    simp only [HSub.hSub, hSub, h, reduceIte]
    simp only [OfNat.ofNat, Zero.zero]

theorem sub_eq_zero_of_equiv {base : NatGtOne} {a b : TZNumeral base} (h: a ≈ b) :
  a - b = 0 := sub_eq_zero_of_le (le_of_equiv h)

theorem sub_eq_zero_of_eq {base : NatGtOne} {a b : TZNumeral base} (h: a = b) :
  a - b = 0 := by
    rw [←h]
    exact sub_eq_zero_of_equiv equiv_refl

theorem hSub_do_digits_cons_nil_eq {base : NatGtOne} {x : base.Fin} {xs : List base.Fin} {n : Nat} :
  hSub.doDigits base (x::xs) [] n =
    if h : n % base.val ≤ x.val then
      ⟨x.val - n % base.val, Nat.sub_sub_lt_of 0 (n % base.val) x.isLt⟩
        :: hSub.doDigits base xs [] (n / base.val)
    else
      ⟨base.val + x.val - n % base.val, Nat.add_sub_lt_of_not_le base.val_pos h⟩
        :: hSub.doDigits base xs [] (n / base.val + 1) := by
    by_cases g : n % base.val ≤ x.val <;> simp only [hSub.doDigits, hSub.doDigits.doDigit, g, reduceDIte]

theorem hSub_do_digits_cons_cons_eq {base : NatGtOne} {x y : base.Fin} {xs ys: List base.Fin} {n : Nat} :
  hSub.doDigits base (x::xs) (y::ys)  n =
    if h : ((y.val + n) % base.val) ≤ x.val then
      ⟨x.val - (y.val + n) % base.val, Nat.sub_sub_lt_of 0 ((y.val + n) % base.val) x.isLt⟩
        :: hSub.doDigits base xs ys ((y.val + n) / base.val)
    else
      ⟨base.val + x.val - (y.val + n) % base.val, Nat.add_sub_lt_of_not_le base.val_pos h⟩
        :: hSub.doDigits base xs ys ((y.val + n) / base.val + 1) := by
    by_cases g : (y.val + n) % base.val ≤ x.val <;> (
        rw [hSub.doDigits.eq_def]
        simp only [g, reduceDIte]
        rw [hSub.doDigits.doDigit]
        simp only [g, reduceDIte]
      )

theorem equiv_do_digits_hSub_do_digits_of_equiv_do_digits_nil {base : NatGtOne}
  {a b : List base.Fin} (h : equiv.doDigits base [] b) :
  equiv.doDigits base (hSub.doDigits base a b 0) a := by
    induction b generalizing a with
    | nil => simp only [hSub_do_digits_nil_zero_eq, equiv_do_digits_refl]
    | cons y ys ih =>
      have h1 : y = 0 ∧ equiv.doDigits base ys [] :=
        equiv_do_digits_cons_nil_iff.mp (equiv_do_digits_symm h)
      match a with
      | [] => simp only [hSub.doDigits, equiv_do_digits_refl]
      | x::xs =>
        simp only [hSub_do_digits_cons_cons_eq, h1.left, Nat.add_zero]
        split
        · have h2 : ↑x - ↑0 % base.val < base.val := by
            rw [Nat.zero_mod, Nat.sub_zero, Fin.toNat_eq_val]; exact x.isLt
          have h3 : ⟨↑x - ↑0 % base.val, h2⟩ = x := by
            simp only [Fin.toNat_eq_val, Nat.zero_mod, Nat.sub_zero, Fin.eta]
          have h5 : equiv.doDigits base (hSub.doDigits base xs ys (↑0 / base.val)) xs := by
            simp only [Nat.zero_div]
            exact ih (equiv_do_digits_symm h1.right)
          simp only [equiv_do_digits_cons_cons_iff]
          exact And.intro h3 h5
        · rename _ => g
          have h2 : ↑0 % base.val ≤ ↑x := by
            simp only [Nat.zero_mod, Fin.toNat_eq_val, Nat.zero_le]
          exact absurd h2 g

theorem sub_equiv_of_zero_equiv {base : NatGtOne} {a b : TZNumeral base} (h: 0 ≈ b) :
  a - b ≈ a := by
    simp only [HSub.hSub, hSub]
    split
    · rename _ => g
      exact equiv_zero_of_le_zero (le_trans g (le_of_equiv (equiv_symm h)))
    · simp only [OfNat.ofNat, Zero.zero, equiv] at ⊢ h
      exact equiv_do_digits_hSub_do_digits_of_equiv_do_digits_nil h

theorem hSub_do_digits_succ_cons_eq {base : NatGtOne} {a ys : List base.Fin} {y : base.Fin}
  {n : Nat} (h : y.val + 1 < base.val) :
  hSub.doDigits base a (⟨y.val + 1, h⟩ :: ys) n = hSub.doDigits base a (y :: ys) (n + 1) := by
    unfold hSub.doDigits
    cases a <;> simp only [Nat.add_assoc, Nat.add_comm 1 n]

theorem hSub_do_digits_eq_hSub_do_digits_nil_of_equiv_do_digits {base : NatGtOne} {a b: List base.Fin} {n : Nat}
  (h: equiv.doDigits base b []) : hSub.doDigits base a b n = hSub.doDigits base a [] n := by
    induction a generalizing b n with
    | nil => simp only [hSub.doDigits]
    | cons x xs ih =>
      match b with
      | [] => rfl
      | y::ys =>
        rw [equiv_do_digits_cons_nil_iff] at h
        have h1 : hSub.doDigits base xs ys (n / base.val)
                = hSub.doDigits base xs [] (n / base.val) := ih h.right
        have h2 : hSub.doDigits base xs ys (n / base.val + 1)
                = hSub.doDigits base xs [] (n / base.val + 1) := ih h.right
        simp only [hSub_do_digits_cons_cons_eq, hSub_do_digits_cons_nil_eq]
        simp only [h.left, OfNat.ofNat, FinBase.ofNat, Nat.zero_mod, Nat.zero_add, h1, h2]

theorem hSub_do_digits_eq_of_equiv_do_digits {base : NatGtOne} {a b c: List base.Fin} {n : Nat}
  (h: equiv.doDigits base b c) : hSub.doDigits base a b n = hSub.doDigits base a c n := by
    induction a generalizing b c n with
    | nil => simp only [hSub.doDigits]
    | cons x xs ih =>
      match b, c with
      | [], [] | y::ys, [] =>
        exact hSub_do_digits_eq_hSub_do_digits_nil_of_equiv_do_digits h
      | [], z::zs =>
        exact Eq.symm (hSub_do_digits_eq_hSub_do_digits_nil_of_equiv_do_digits (equiv_do_digits_symm h))
      | y::ys, z::zs =>
        rw [equiv_do_digits_cons_cons_iff] at h
        have h1 : hSub.doDigits base xs ys ((↑z + n) / base.val)
                = hSub.doDigits base xs zs ((↑z + n) / base.val) := ih h.right
        have h2 : hSub.doDigits base xs ys ((↑z + n) / base.val + 1)
                = hSub.doDigits base xs zs ((↑z + n) / base.val + 1) := ih h.right
        simp only [hSub_do_digits_cons_cons_eq, h.left]
        split
        · rw [List.cons_eq_cons]; exact And.intro rfl h1
        · rw [List.cons_eq_cons]; exact And.intro rfl h2

theorem sub_eq_of_equiv {base : NatGtOne} {a b c : TZNumeral base} (h: b ≈ c) :
  a - b = a - c := by
    if g : b < a then
      have h1 : c < a := lt_of_equiv_of_lt (equiv_symm h) g
      have h2 : ¬ a ≤ b := (lt_iff_le_and_not_le.mp g).right
      have h3 : ¬ a ≤ c := (lt_iff_le_and_not_le.mp h1).right
      simp only [HSub.hSub, hSub, h2, h3, reduceIte, eq_iff_digits_eq]
      exact hSub_do_digits_eq_of_equiv_do_digits h
    else
      have h1 : ¬ c < a := fun t : c < a ↦ absurd (lt_of_equiv_of_lt h t) g
      have h2 : a ≤ b := le_iff_not_lt.mpr g
      have h3 : a ≤ c := le_iff_not_lt.mpr h1
      simp only [HSub.hSub, hSub, h2, h3, reduceIte]

theorem sub_equiv_of_equiv_zero {base : NatGtOne} {a b : TZNumeral base}
  (h: b ≈ 0) :  a - b ≈ a := by
    calc a - b = a - 0 := sub_eq_of_equiv h
      _ ≈ a := sub_zero_equiv

theorem equiv_do_digits_nil_hSub_do_digits_of_equiv_do_digits_of_equiv_do_digits {base : NatGtOne} {a b: List base.Fin}
  {n : Nat} (h1: equiv.doDigits base [] a) (h2: b.toNat base + n ≤ ([] : List base.Fin).toNat base) :
  equiv.doDigits base (hSub.doDigits base [] b n) (hSub.doDigits base a b n) := by
    have h3 : b.toNat base = 0 ∧ n = 0 := by
      simp only [List.toNat_nil_eq, OfNat.ofNat, Nat.le_zero_eq] at h2
      exact Nat.eq_zero_of_add_eq_zero h2
    have h4 : equiv.doDigits base [] b := equiv_do_digits_nil_of_toNat_eq_zero h3.left
    have h5 : equiv.doDigits base (hSub.doDigits base a b 0) a := equiv_do_digits_hSub_do_digits_of_equiv_do_digits_nil h4
    simp only [h3.right, hSub.doDigits]
    exact equiv_do_digits_trans h1 (equiv_do_digits_symm h5)

theorem equiv_do_digits_hSub_do_digits_of_equiv_do_digits_of_equiv_do_digits {base : NatGtOne}
  {a b c : List base.Fin} {n : Nat} (h1: equiv.doDigits base a b) (h2: c.toNat base + n ≤ a.toNat base) :
  equiv.doDigits base (hSub.doDigits base a c n) (hSub.doDigits base b c n) := by
    induction a generalizing b c n with
    | nil =>
      exact equiv_do_digits_nil_hSub_do_digits_of_equiv_do_digits_of_equiv_do_digits h1 h2
    | cons x xs ih =>
      have h2' : c.toNat base + n ≤ b.toNat base := by rwa [toNat_eq_of_equiv_do_digits h1] at h2
      match b with
      | [] =>
        exact
          equiv_do_digits_symm (
            equiv_do_digits_nil_hSub_do_digits_of_equiv_do_digits_of_equiv_do_digits
              (equiv_do_digits_symm h1) h2'
          )
      | y::ys =>
        have h1' : x = y ∧ equiv.doDigits base xs ys := equiv_do_digits_cons_cons_iff.mp h1
        simp only [List.cons_toNat_eq, CoeOut.coe, Fin.toNat] at h2 h2'
        simp only [← h1'.left]
        match c with
        | [] =>
          simp only [List.toNat_nil_eq, Nat.zero_add] at h2 h2'
          simp only [hSub_do_digits_cons_nil_eq]
          split
          · have h3 : ([] : List base.Fin).toNat base + n / base.val ≤ xs.toNat base := by
              simp only [List.toNat_nil_eq, Nat.zero_add]
              exact Nat.div_le_of_le_of_lt h2 x.isLt
            simp only [equiv_do_digits_cons_cons_iff, true_and]
            exact (ih h1'.right) h3
          · rename _ => g
            have h3 : ([] : List base.Fin).toNat base + (n / base.val + 1) ≤ xs.toNat base := by
              simp only [List.toNat_nil_eq, Nat.zero_add]
              exact Nat.succ_div_le_of_not_le_of_le_of_lt g h2 x.isLt
            simp only [equiv_do_digits_cons_cons_iff, true_and]
            exact (ih h1'.right) h3
        | z::zs =>
          simp only [List.cons_toNat_eq, CoeOut.coe, Fin.toNat] at h2 h2'
          simp only [hSub_do_digits_cons_cons_eq]
          split
          · have h3 : zs.toNat base + ((↑z + n) / base.val) ≤ xs.toNat base :=
              Nat.add_div_le_of_le_of_lt h2 x.isLt
            simp only [equiv_do_digits_cons_cons_iff, true_and]
            exact (ih h1'.right) h3
          · rename _ => g
            have h3 : zs.toNat base + ((↑z + n) / base.val + 1) ≤ xs.toNat base :=
              Nat.succ_add_add_div_le_of_not_le_of_le_of_lt g h2 x.isLt
            simp only [equiv_do_digits_cons_cons_iff, true_and]
            exact (ih h1'.right) h3

theorem sub_equiv_of_equiv {base : NatGtOne} {a b c: TZNumeral base} (h: a ≈ b) :
  a - c ≈ b - c := by
    if g : a ≤ c then
      have h1 : b ≤ c := le_of_equiv_of_le (equiv_symm h) g
      simp only [HSub.hSub, hSub, g, h1, reduceIte]
      exact equiv_refl
    else
      have h1 : ¬ b ≤ c := by
        intro h2
        exact absurd (le_of_equiv_of_le h h2) g
      simp only [HSub.hSub, hSub, g, h1, reduceIte, equiv_iff_equiv_do_digits_digits]
      exact equiv_do_digits_hSub_do_digits_of_equiv_do_digits_of_equiv_do_digits h (toNat_le_of_le_do_digits (le_of_not_le g))

theorem hSub_do_digits_zero_eq_of_eq_ofNat_of_le {base : NatGtOne} {a b : List base.Fin} {y : base.Fin} {n : Nat}
  (hn : n = b.toNat base) (h : b ≤ a) : hSub.doDigits base a b 0 = hSub.doDigits base a [] n := by
    induction n generalizing a b with
    | zero =>
      have : equiv.doDigits base [] b := equiv_do_digits_nil_of_toNat_eq_zero (Eq.symm hn)
      -- sub_eq_of_equiv
      sorry
    | succ k ih => sorry

theorem hSub_do_digits_toNat_eq {base : NatGtOne} {n : Nat} {a b : List base.Fin}
  {n : Nat} (h : b.toNat base + n ≤ a.toNat base) :
  (hSub.doDigits base a b n).toNat base = (a.toNat base) - (b.toNat base) - n := by
    sorry

end TZNumeral
