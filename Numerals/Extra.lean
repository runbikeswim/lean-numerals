/-
Copyright (c) 2025, 2026 Dr. Stefan Kusterer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Stefan Kusterer
-/

/-
TODO : remove
for showing that a proposition and its opposite cannot both be true, classical logic
(with exclusion of the middle) is not required
-/
example (p : Prop) : ¬(p ∧ ¬p) := fun t : p ∧ ¬p ↦ absurd t.left t.right

/-
TODO : remove
classical logic is required to show that if the opposite of a proposition leads to a
contradiction (False), the proposition itself is true
-/
example (p : Prop) (h : ¬p → False) : p := Classical.not_not.mp (fun t : ¬p ↦ h t)

namespace  Classical

theorem imp_iff_not_imp_not {p q : Prop} : (p → q) ↔ (¬q → ¬p) := by
  rw [← Classical.or_iff_not_imp_left, or_comm, Classical.or_iff_not_imp_left, Classical.not_not]

theorem iff_iff_not_iff_not {p q : Prop} : (p ↔ q) ↔ (¬p ↔ ¬q) := by
  constructor
  · intro h
    exact not_congr h
  · intro h
    have : ¬¬p ↔ ¬¬q := not_congr h
    simp only [Classical.not_not] at this
    assumption

end Classical

namespace Nat

theorem succ_mod_of_succ_mod_pos {a b : Nat} (ha : 0 < (a + 1) % b) :
  (a + 1) % b = a % b + 1 := by
  have h1 : a + 1 = b * (a / b) + (a + 1) % b := by
    calc a + 1 = b * ((a + 1) / b) + (a + 1) % b := Eq.symm (Nat.div_add_mod (a + 1) b)
      _ =  b * (a / b) + (a + 1) % b := by rw [Nat.succ_div_of_mod_ne_zero (Nat.ne_zero_iff_zero_lt.mpr ha)]
  have h2 : a + 1 = b * (a / b) + a % b + 1 := by rw [Nat.div_add_mod a b]
  exact Nat.add_left_cancel (Eq.trans (Eq.symm h1) h2)

theorem mod_of_succ_mod_eq_zero_of {a b : Nat} (ha : 0 = (a + 1) % b) (hb : 1 < b):
  a % b = b - 1 := by
  have h1 : a % b = a - b * (a / b) := Nat.mod_eq_sub_mul_div
  have h2 : a + 1 = b * (a / b) + b := by
    calc a + 1 = b * ((a + 1) / b) + (a + 1) % b := Eq.symm (Nat.div_add_mod (a + 1) b)
      _ = b * ((a + 1) / b) := by rw [← ha, Nat.add_zero]
      _ = b * (a / b + 1) := by rw [Nat.succ_div_of_mod_eq_zero (Eq.symm ha)]
      _ = b * (a / b) + b := Nat.mul_add_one b (a / b)
  have h3 : a - b * (a / b) = b - 1 := by
    calc a - b * (a / b) = a + 1 - 1 - b * (a / b) := by rw [Nat.add_sub_cancel a 1]
      _ = b * (a / b) + b - 1 - b * (a / b) := by rw [h2]
      _ = b * (a / b) + (b - 1) - b * (a / b) := by rw [Nat.add_sub_assoc (Nat.le_of_lt hb) (b * (a / b))]
      _ = b - 1 := by rw [Nat.add_sub_self_left (b * (a / b)) (b -1)]
  exact Eq.trans h1 h3

theorem sub_sub_lt_of {b x : Nat} (y c : Nat) (hx : x < b) :
  x - y - c < b := by
    calc x - y - c ≤ x - y := Nat.sub_le (x - y) c
      _ ≤ x := Nat.sub_le x y
      _ < b := hx

theorem add_sub_lt_of_not_le {b x c : Nat} (hb : 0 < b) (h : ¬ c ≤ x) : b + x - c < b := by
  calc b + x - c < b + x - x := Nat.sub_lt_sub_left (Nat.lt_add_of_pos_left hb) (Nat.lt_of_not_le h)
    _ = b := by simp only [Nat.add_sub_cancel]

theorem add_sub_sub_lt_of_not_le {b x y c : Nat} (hb : 0 < b) (h : ¬ y + c ≤ x) : b + x - y - c < b := by
  rw [← Nat.sub_add_eq (b + x) y c]
  exact add_sub_lt_of_not_le hb h

theorem add_ne_zero_of_ne_zero {n : Nat} (h : n ≠ 0) (m : Nat) : n + m ≠ 0 := by
  have h1 : 0 < n := Nat.pos_iff_ne_zero.mpr h
  have h2 : 0 < n + m := Nat.add_pos_left h1 m
  exact Nat.pos_iff_ne_zero.mp h2

/-
This lemma is used for asserting that `base` is greater than `0`.
`1 < base` is always requested but sometimes `0 < base` is need as assumption
for theorems used in proofs.
-/
theorem pos_of_one_lt {a : Nat} (h : 1 < a) : 0 < a := (Nat.lt_trans (by decide)) h

theorem add_sub_lt_of {a b c : Nat} (h1 : b < a) (h2 : b < c) : a + b - c < a := by
  if g1 : c ≤ a then
    have h3 : a + b - c = a - (c - b) := Nat.Simproc.add_sub_le a (Nat.le_of_lt h2)
    have h4 : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le b) h1
    have h5 : 0 < c - b := Nat.sub_pos_of_lt h2
    rw [h3]
    exact (Nat.sub_lt h4) h5
  else -- c > a
    have h3 : a < c := Nat.lt_of_not_le g1
    if g2 : b = 0 then
      have h4 : a + b - c = 0 := by
        simp only [g2, Nat.add_zero, Nat.sub_eq_zero_of_le (Nat.le_of_lt h3)]
      have h5 : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le b) h1
      rwa [h4]
    else
      have h4 : 0 < b := Nat.pos_of_ne_zero g2
      have h5 : a + 0 < a + b := Nat.add_lt_add_left h4 a
      have h6 : a < a + b := by rwa [Nat.add_zero] at h5
      have h7 : a + b - a = b := by simp only [Nat.add_sub_cancel_left]
      have h8 : a + b - c < a + b - a := Nat.sub_lt_sub_left h6 h3
      have h9 : a + b - c < b := by rw (occs := .pos [2]) [← h7]; exact h8
      exact Nat.lt_trans h9 h1

theorem eq_zero_of_one_lt_of_mod_eq_zero_of_lt {a b : Nat}
  (h1 : 1 < b) (h2 : a % b = 0) (h3 : a < b) : a = 0 := by
  have h4 : b ∣ a  := Nat.dvd_iff_mod_eq_zero.mpr h2
  have h5 : a < b := Or.resolve_left (.inr h3) (Nat.ne_zero_of_lt h1)
  exact Nat.eq_zero_of_dvd_of_lt h4 h5

theorem mod_ne_zero_of_one_lt_of_div_zero_of_ne {a b : Nat}
  (h1 : 1 < b) (h2 : a / b = 0) (h3 : a ≠ 0) : a % b ≠ 0 := by
  have h4 : a < b := Nat.lt_of_div_eq_zero (Nat.pos_of_one_lt h1) h2
  intro h5
  have h6 : a = 0 := eq_zero_of_one_lt_of_mod_eq_zero_of_lt h1 h5 h4
  contradiction

theorem add_mul_mod_eq {a b base : Nat} (halt : a < base) : (a + base * b) % base = a := by
  rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt halt]

theorem add_mul_div_eq {a b base : Nat} (halt : a < base) : (a + base * b) / base = b := by
  have : 0 < base := Nat.lt_of_le_of_lt (Nat.zero_le a) halt
  rw [Nat.add_mul_div_left a b this]
  simp only [(div_eq_zero_iff_lt this).mpr halt, Nat.zero_add]

theorem add_mul_mod_eq_iff_eq_of {a b c d base : Nat} (halt : a < base) (hclt : c < base) :
  (a + base * b) % base = (c + base * d) % base ↔ a = c := by
  rw [add_mul_mod_eq halt, add_mul_mod_eq hclt]

theorem add_mul_div_eq_iff_eq_of {a b c d base : Nat} (halt : a < base) (hclt : c < base) :
  (a + base * b) / base = (c + base * d) / base ↔ b = d := by
  have : 0 < base := Nat.lt_of_le_of_lt (Nat.zero_le a) halt
  rw [Nat.add_mul_div_left a b this, Nat.add_mul_div_left c d this]
  rw [(Nat.div_eq_zero_iff_lt this).mpr halt, Nat.zero_add]
  rw [(Nat.div_eq_zero_iff_lt this).mpr hclt, Nat.zero_add]

theorem mod_eq_mod_of_eq {a b base : Nat} (h: a = b) : a % base = b % base := by
  rw [h]

theorem div_eq_div_of_eq {a b base : Nat} (h: a = b) : a / base = b / base := by
  rw [h]

theorem add_mul_eq_iff_eq_and_eq_of {a b c d base : Nat} (halt : a < base) (hclt : c < base) :
  a + base * b = c + base * d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h1 : (a + base * b) % base = (c + base * d) % base := mod_eq_mod_of_eq h
    have h2 : (a + base * b) / base = (c + base * d) / base := div_eq_div_of_eq h
    exact And.intro ((add_mul_mod_eq_iff_eq_of halt hclt).mp h1) ((add_mul_div_eq_iff_eq_of halt hclt).mp h2)
  · intro h
    rw [h.left, h.right]

theorem add_mul_lt_of_lt_of_lt {a b x y base : Nat} (hab : a < b) (hx : x < base) :
  x + base * a < y + base * b := by
  calc x + base * a < base + base * a := Nat.add_lt_add_right hx (base * a)
    _ = base * 1 + base * a := by rw [Nat.mul_one]
    _ = base * (a + 1) := by rw [← Nat.left_distrib base 1 a, Nat.add_comm]
    _ ≤ base * b := Nat.mul_le_mul_left base (Nat.succ_le_of_lt hab)
    _ ≤ y + base * b := Nat.le_add_left (base * b) y

theorem add_mul_le_iff_le_of {a b x y base : Nat} (hab: a ≠ b) (hx : x < base) (hy : y < base)  :
  x + base * a ≤ y + base * b ↔ a ≤ b := by
  constructor
  · intro h
    false_or_by_contra; rename _ => hc
    have : y + base * b < x + base * a := add_mul_lt_of_lt_of_lt (Nat.lt_of_not_le hc) hy
    exact absurd h (Nat.not_le_of_lt this)
  · intro h
    have : x + base * a < y + base * b := add_mul_lt_of_lt_of_lt (Nat.lt_of_le_of_ne h hab) hx
    exact Nat.le_of_lt this

theorem sub_add_mul_sub_eq_of {a b x y base : Nat} (hab: b ≤ a) (hxy : y ≤ x):
  x - y + base * (a - b) = x + base * a - (y + base * b) := by
  have : base * b ≤ base * a := Nat.mul_le_mul_left base hab
  simp only [Nat.mul_sub_left_distrib, ← Nat.add_sub_assoc this]
  simp only [← Nat.sub_add_comm hxy, Nat.sub_sub]

theorem add_sub_add_mul_sub_sub_eq_of {a b x y base : Nat}
  (hab: b < a ) (hy : y < base) (hb : 1 < base):
  base + x - y + base * (a - b - 1) = x + base * a - (y + base * b) := by
  have h1 : 0 < base := Nat.lt_trans (by decide) hb
  have h2 : b ≤ a := Nat.le_of_lt hab
  have h3 : 0 < a - b :=  Nat.sub_pos_of_lt hab
  have h4 : 1 ≤ a - b := Nat.succ_le_iff.mpr h3
  have h5 : base ≤ base * (a - b) := by
    rw (occs := .pos [1]) [← Nat.mul_one base]
    exact (Nat.mul_le_mul_left_iff h1).mpr h4
  have h6 : y ≤ base + x := Nat.le_of_lt (Nat.lt_add_right x hy)
  have h7 : base + base * b ≤ base * a := by
    rwa [Nat.mul_sub_left_distrib base a b, Nat.le_sub_iff_add_le (Nat.mul_le_mul_left base h2)] at h5
  have h8 : y + base * b ≤ base * a := Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt hy) (base * b)) h7
  have h9 : y + base * b ≤ x + base * a := Nat.le_trans h8 (Nat.le_add_left (base * a) x)
  rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.add_sub_assoc h5 (base + x - y)]
  rw [sub_add_mul_sub_eq_of h2 h6]
  rw (occs := .pos [1]) [Nat.add_assoc]
  rw [Nat.add_sub_assoc h9 base, Nat.add_sub_cancel_left base]

/-
n ≤ ↑x + base.val * xs.toNat base
↑x < base.val
⊢ n / base.val ≤ xs.toNat base

a := n
b := base.val
c := ↑x
d := xs.toNat base
-/

theorem div_le_of_le_of_lt {a b c d : Nat} (ha : a ≤ c + b * d) (hb : c < b) : a / b ≤ d := by
  have h0 : 0 < b := (Nat.lt_of_le_of_lt (Nat.zero_le c) hb)
  have h1 : b > 0 := Nat.gt_of_not_le (Nat.not_le_of_lt h0)
  have h2 : (c + b * d) / b = d := by
    calc (c + b * d) / b = (b * d + c) / b := by rw [Nat.add_comm]
      _ = d + c / b := Nat.mul_add_div h1 d c
      _ = d + 0 := by rw [(Nat.div_eq_zero_iff_lt h0).mpr hb]
      _ = d := Nat.add_zero d
  exact Nat.le_trans (Nat.div_le_div_right ha) (Nat.le_of_eq h2)

/-
↑z + base.val * zs.toNat base + n ≤ ↑x + base.val * xs.toNat base
(↑z + n) % base.val ≤ ↑x
⊢ zs.toNat base + ((↑z + n) / base.val) ≤ xs.toNat base

a := n
b := base.val
c : ↑x
d := xs.toNat base
e := ↑z
f := zs.toNat base
-/

theorem add_div_le_of_le_of_lt {a b c d e f : Nat} (ha : e + b * f + a ≤ c + b * d) (hb : c < b) :
  f + (e + a) / b ≤ d := by
    have h0 : 0 < b := (Nat.lt_of_le_of_lt (Nat.zero_le c) hb)
    have h1 : b > 0 := Nat.gt_of_not_le (Nat.not_le_of_lt h0)
    have h2 : (c + b * d) / b = d := by
      calc (c + b * d) / b = (b * d + c) / b := by rw [Nat.add_comm c (b * d)]
        _ = d + c / b := Nat.mul_add_div h1 d c
        _ = d + 0 := by rw [(Nat.div_eq_zero_iff_lt h0).mpr hb]
        _ = d := Nat.add_zero d
    have h3 : (e + b * f + a) / b ≤ (c + b * d) / b := Nat.div_le_div_right ha
    have h4 : (e + b * f + a) / b = f + (e + a) / b := by
      calc (e + b * f + a) / b = (b * f + e + a) / b := by rw [Nat.add_comm e (b * f)]
        _ = (b * f + (e + a)) / b := by rw [Nat.add_assoc (b * f) e a]
        _ = f + (e + a) / b := Nat.mul_add_div h1 f (e + a)
    rwa [← h2, ← h4] -- exact h3


/-
theorem div_lt_div_of_lt_of_dvd {a b d : Nat} (hdb : d ∣ b) (h : a < b) : a / d < b / d
-/
theorem div_succ_le_of_lt_mul {a b c : Nat} (habc: a < b * c) (hb : 0 < b) : a / b + 1 ≤ c := by
  have h1 : b * c / b = c := Nat.div_eq_of_eq_mul_left hb (Nat.mul_comm b c)
  have h2 : a / b < b * c / b := Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_mul_right b c) habc
  exact Nat.succ_le_of_lt (by rwa [h1] at h2)

/-
theorem div_succ_le_of_pos_of_le_mul {a b c : Nat} (hab : 0 < a % b) (habc : a ≤ b * c) (hb : 0 < b) : a / b + 1 ≤ c := by
  let a' := b * (a / b)
  have h1 : a = a' + a % b := by
    unfold a'
    rw (occs := .pos [1]) [← Nat.div_add_mod a b]
  have h2 : a' < a := by rw [h1]; exact Nat.lt_add_of_pos_right hab
  have h3 : a' < b * c := Nat.lt_of_lt_of_le h2 habc
  have h4 : a' / b + 1 ≤ c := div_succ_le_of_lt_mul h3 hb
  have h5 : a' / b = a / b := by
    unfold a'
    exact Nat.mul_div_cancel_left (a / b) hb
  rwa [← h5]
-/

/-
¬ n % base.val ≤ ↑x
n ≤ ↑x + base.val * xs.toNat base
x < b
⊢ n / base.val + 1 ≤ xs.toNat base

a := n
b := base.val
c := ↑x
d := xs.toNat base
-/

theorem succ_div_le_of_not_le_of_le_of_lt {a b c d : Nat} (habc : ¬ a % b ≤ c)
  (hacbd : a ≤ c + b * d) (hb : c < b) : a / b + 1 ≤ d := by
    rw [Nat.add_comm c (b * d)] at hacbd
    let a' := a - a % b
    have h1 : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le c) hb
    have h2 : c < a % b := Nat.lt_of_not_le habc
    have h3 : c < a := Nat.lt_of_lt_of_le h2 (Nat.mod_le a b)
    have h4 : a - a % b < a - c := Nat.sub_lt_sub_left h3 h2
    have h5 : a - c ≤ b * d := Nat.sub_le_of_le_add hacbd
    have h6 : a' < b * d := by
      unfold a'
      exact Nat.lt_of_lt_of_le h4 h5
    have h7 : a' / b + 1 ≤ d := div_succ_le_of_lt_mul h6 h1
    have h8 : a / b = a' / b := by
      unfold a'
      exact Nat.div_eq_sub_mod_div
    rwa [h8]

/-
↑z + base.val * zs.toNat base + n ≤ ↑x + base.val * xs.toNat base
¬ (↑z + n) % base.val ≤ ↑x
⊢ zs.toNat base + ((↑z + n) / base.val + 1) ≤ xs.toNat base

a := n
b := base.val
c := ↑x
d := xs.toNat base
e := ↑z
f := zs.toNat base
-/

theorem succ_add_add_div_le_of_not_le_of_le_of_lt {a b c d e f : Nat} (habc : ¬ (e + a) % b ≤ c)
  (hacbd : e + b * f + a ≤ c + b * d) (hb : c < b) : f + (e + a) / b + 1 ≤ d := by
    let a' := e + b * f + a
    have h1 : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le c) hb
    have h2 : e + b * f + a = b * f + (e + a) := by
      rw [Nat.add_comm e (b * f), Nat.add_assoc (b * f) e a]
    have h3 : a' = b * f + (e + a) := by
      unfold a'
      exact h2
    have h4 : ¬ a' % b ≤ c := by
      unfold a'
      rw [h2, Nat.mul_add_mod]
      exact habc
    have h5 : a' ≤ c + b * d := by unfold a'; exact hacbd
    have h6 : a' / b + 1 ≤ d := succ_div_le_of_not_le_of_le_of_lt h4 h5 hb
    have h7 : (e + b * f + a) / b = f + (e + a) / b := by
      rw [h2]
      exact Nat.mul_add_div h1 f (e + a)
    unfold a' at h6
    rwa [h7] at h6

end Nat

section List

namespace List

/-
asserts the obvious fact that if `p` is true for all elements of a non-empty
list `l`, it particular holds for the last element in the list provided by `List.getLast`.
-/
theorem getLast_true_of_all_true_of_ne_nil {α : Type} (l : List α) (p : α → Bool)
  (ha : l.all p) (hn : l ≠ []) : p (l.getLast hn) := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at ha
    match xs with
    | [] =>
      rw [List.getLast_singleton]
      exact ha.left
    | xxs::xss =>
      have : xxs::xss ≠ [] := List.cons_ne_nil xxs xss
      rw [List.getLast_cons_cons]
      exact ih ha.right this

end List
end List

/-
abbrev ne_zero_imp_coe_ne_zero {α β : Type} [CoeOut α β] [Zero α] [Zero β] (a : α) : Prop :=
  a ≠ 0 → (a : β) ≠ 0

def dec_ne_zero_imp_coe_ne_zero {α β : Type} [CoeOut α β]
  [za : Zero α] [zb : Zero β] [da : DecidableEq α] [db : DecidableEq β] (a : α) :
  Decidable (@ne_zero_imp_coe_ne_zero α β c za zb a) :=
  if g1 : a ≠ 0 then
    if g2 : (a : β) ≠ 0 then
      isTrue (fun _ ↦ g2)
    else
      isFalse (by
        simp only [ne_zero_imp_coe_ne_zero, Decidable.not_imp_iff_and_not]
        exact And.intro g1 g2
      )
  else
    isTrue (by intro h1; contradiction)
-/
