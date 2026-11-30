import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11NestedSophieDivisibility

def sophieMinus (s : ℕ) : ℕ :=
  2 ^ s + 1 - 2 ^ ((s + 1) / 2)

def sophiePlus (s : ℕ) : ℕ :=
  2 ^ s + 1 + 2 ^ ((s + 1) / 2)

private theorem sophie_shift_le (s : ℕ) : (2 : ℕ) ^ ((s + 1) / 2) ≤ 2 ^ s + 1 :=
  (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show (s + 1) / 2 ≤ s by omega)).trans
    (Nat.le_add_right _ _)

private theorem cast_sophieMinus (s M : ℕ) :
    (sophieMinus s : ZMod M) = 2 ^ s + 1 - 2 ^ ((s + 1) / 2) := by
  simp only [sophieMinus, Nat.cast_sub (sophie_shift_le s), Nat.cast_add,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

private theorem cast_sophiePlus (s M : ℕ) :
    (sophiePlus s : ZMod M) = 2 ^ s + 1 + 2 ^ ((s + 1) / 2) := by
  simp only [sophiePlus, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

private theorem odd_power_shape {R : Type*} [CommRing R] {x : R}
    (hSquare : x ^ 2 = -1) (k : ℕ) :
    x ^ (2 * k + 1) + 1 =
      if k % 4 = 0 ∨ k % 4 = 3 then (x + 1) * x ^ k else -((x + 1) * x ^ k) := by
  have hFourth : x ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, hSquare]
    ring
  have hReduce (a : ℕ) : x ^ a = x ^ (a % 4) := by
    conv_lhs => rw [← Nat.mod_add_div a 4, pow_add, pow_mul, hFourth, one_pow, mul_one]
  rw [hReduce (2 * k + 1), hReduce k]
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hk with hk | hk | hk | hk
  · rw [show (2 * k + 1) % 4 = 1 by omega, hk, if_pos (Or.inl rfl), pow_zero, mul_one, pow_one]
  · rw [show (2 * k + 1) % 4 = 3 by omega, hk, if_neg (by decide), pow_one]
    calc
      x ^ 3 + 1 = -((x + 1) * x) + (x + 1) * (x ^ 2 + 1) := by ring
      _ = -((x + 1) * x) := by rw [hSquare, neg_add_cancel, mul_zero, add_zero]
  · rw [show (2 * k + 1) % 4 = 1 by omega, hk, if_neg (by decide), hSquare]
    ring
  · rw [show (2 * k + 1) % 4 = 3 by omega, hk, if_pos (Or.inr rfl)]
    calc
      x ^ 3 + 1 = x ^ 3 + x ^ 4 := by rw [hFourth]
      _ = (x + 1) * x ^ 3 := by ring

private theorem nested_power_identity {R : Type*} [CommRing R] {p q k : ℕ}
    (hp : Odd p) (hq : q = 2 * k + 1) {a : R} (ha : a = 1 ∨ a = -1)
    (hRoot : (2 : R) ^ ((p + 1) / 2) = a * ((2 : R) ^ p + 1)) :
    (2 : R) ^ (p * q) + 1 =
      (if k % 4 = 0 ∨ k % 4 = 3 then a else -a) * (2 : R) ^ ((p * q + 1) / 2) := by
  let x : R := 2 ^ p
  let v : R := 2 ^ ((p + 1) / 2)
  change v = a * (x + 1) at hRoot
  have haSquare : a ^ 2 = 1 := by rcases ha with rfl | rfl <;> ring
  have hvSquare : v ^ 2 = 2 * x := by
    obtain ⟨d, hpEq⟩ := hp
    have hExp : (p + 1) / 2 * 2 = p + 1 := by omega
    dsimp only [v, x]
    rw [← pow_mul, hExp, pow_succ]
    ring
  have hxSquare : x ^ 2 = -1 := eq_neg_of_add_eq_zero_left (calc
    x ^ 2 + 1 = (x + 1) ^ 2 - 2 * x := by ring
    _ = v ^ 2 - 2 * x := by rw [hRoot, mul_pow, haSquare, one_mul]
    _ = 0 := by rw [hvSquare, sub_self])
  have hExp : (p * q + 1) / 2 = (p + 1) / 2 + p * k := by
    rw [hq, show p * (2 * k + 1) + 1 = (p + 1) + 2 * (p * k) by ring]
    omega
  have hNumer : (2 : R) ^ (p * q) = x ^ q := pow_mul _ _ _
  have hShift : (2 : R) ^ ((p * q + 1) / 2) = v * x ^ k := by
    rw [hExp, pow_add, pow_mul]
  rw [hNumer, hShift, hq, odd_power_shape hxSquare]
  by_cases hSign : k % 4 = 0 ∨ k % 4 = 3
  · rw [if_pos hSign, if_pos hSign, hRoot]
    calc
      (x + 1) * x ^ k = a ^ 2 * ((x + 1) * x ^ k) := by rw [haSquare, one_mul]
      _ = a * (a * (x + 1) * x ^ k) := by ring
  · rw [if_neg hSign, if_neg hSign, hRoot]
    calc
      -((x + 1) * x ^ k) = -(a ^ 2 * ((x + 1) * x ^ k)) := by rw [haSquare, one_mul]
      _ = -a * (a * (x + 1) * x ^ k) := by ring

/-- At an odd multiple of an odd index, the Sophie divisors keep their signs
for multipliers congruent to 1 or 7 modulo 8 and swap signs otherwise. -/
theorem nested_sophie_divisibility_by_remainder {p q : ℕ} (hp : Odd p) (hq : Odd q) :
    if q % 8 = 1 ∨ q % 8 = 7 then
      sophieMinus p ∣ sophieMinus (p * q) ∧ sophiePlus p ∣ sophiePlus (p * q)
    else
      sophieMinus p ∣ sophiePlus (p * q) ∧ sophiePlus p ∣ sophieMinus (p * q) := by
  obtain ⟨k, hqEq⟩ := hq
  have hMinusBase :
      (2 : ZMod (sophieMinus p)) ^ ((p + 1) / 2) = 1 * ((2 : ZMod (sophieMinus p)) ^ p + 1) := by
    have hCast := cast_sophieMinus p (sophieMinus p)
    rw [ZMod.natCast_self] at hCast
    simpa only [one_mul] using (sub_eq_zero.mp hCast.symm).symm
  have hPlusBase :
      (2 : ZMod (sophiePlus p)) ^ ((p + 1) / 2) = -1 * ((2 : ZMod (sophiePlus p)) ^ p + 1) := by
    have hCast := cast_sophiePlus p (sophiePlus p)
    rw [ZMod.natCast_self] at hCast
    simpa only [neg_one_mul] using eq_neg_of_add_eq_zero_right hCast.symm
  have hMinus := nested_power_identity hp hqEq (Or.inl rfl) hMinusBase
  have hPlus := nested_power_identity hp hqEq (Or.inr rfl) hPlusBase
  by_cases hSign : k % 4 = 0 ∨ k % 4 = 3
  · simp only [if_pos hSign, one_mul] at hMinus
    simp only [if_pos hSign, neg_one_mul] at hPlus
    rw [if_pos (show q % 8 = 1 ∨ q % 8 = 7 by omega)]
    constructor
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [cast_sophieMinus, hMinus, sub_self]
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [cast_sophiePlus, hPlus, neg_add_cancel]
  · simp only [if_neg hSign, neg_one_mul] at hMinus
    simp only [if_neg hSign, neg_neg, one_mul] at hPlus
    rw [if_neg (show ¬ (q % 8 = 1 ∨ q % 8 = 7) by omega)]
    constructor
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [cast_sophiePlus, hMinus, neg_add_cancel]
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [cast_sophieMinus, hPlus, sub_self]

/-- Each Sophie divisor at an odd index divides a distinct one of the two
Sophie factors at any odd multiple. -/
theorem nested_sophie_divisibility {p q : ℕ} (hp : Odd p) (hq : Odd q) :
    (sophieMinus p ∣ sophieMinus (p * q) ∧ sophiePlus p ∣ sophiePlus (p * q)) ∨
    (sophieMinus p ∣ sophiePlus (p * q) ∧ sophiePlus p ∣ sophieMinus (p * q)) := by
  have h := nested_sophie_divisibility_by_remainder hp hq
  split at h
  · exact Or.inl h
  · exact Or.inr h

#print axioms nested_sophie_divisibility_by_remainder
#print axioms nested_sophie_divisibility

end OMA.Erdos1052Z11NestedSophieDivisibility
