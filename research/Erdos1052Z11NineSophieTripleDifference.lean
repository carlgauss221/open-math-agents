import Erdos1052Z11NineSophieLowElevenFactor
import Mathlib.Tactic.Ring
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieTripleDifference

open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 15000

private theorem shift_le_power {u : ℕ} (hu : 9823 ≤ u) :
    (2 : ℕ) ^ ((u + 1) / 2) ≤ 2 ^ (u - 1) :=
  Nat.pow_le_pow_right Nat.zero_lt_two (by omega)

private theorem twice_shift_is_difference {u : ℕ} (hu : 9823 ≤ u) :
    sophiePlus u = sophieMinus u + 2 * (2 : ℕ) ^ ((u + 1) / 2) := by
  have hShift := (shift_le_power hu).trans (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le u 1))
  unfold sophiePlus sophieMinus
  omega

private theorem square_le_twenty_times_block {u c : ℕ} (hu : 9823 ≤ u) (hOdd : Odd u)
    (sign : Bool) (hc : c = 1 ∨ c = 5)
    (hScale : (if sign then sophiePlus u else sophieMinus u) =
      c * (if sign then plusBlock u else minusBlock u)) :
    ((2 : ℕ) ^ ((u + 1) / 2)) ^ 2 ≤ 20 * (if sign then plusBlock u else minusBlock u) := by
  have huMod := Nat.odd_iff.mp hOdd
  have hSquare : ((2 : ℕ) ^ ((u + 1) / 2)) ^ 2 = 4 * (2 : ℕ) ^ (u - 1) := by
    rw [← pow_mul, show (u + 1) / 2 * 2 = 2 + (u - 1) by omega, pow_add]
    rfl
  have hTop : (2 : ℕ) ^ u = 2 ^ (u - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ u)]
  have hRadical := shift_le_power hu
  have hMinus : (2 : ℕ) ^ (u - 1) ≤ sophieMinus u := by
    unfold sophieMinus
    omega
  have hPlus : (2 : ℕ) ^ (u - 1) ≤ sophiePlus u := by
    rw [twice_shift_is_difference hu]
    exact hMinus.trans (Nat.le_add_right _ _)
  have hLimit : (2 : ℕ) ^ (u - 1) ≤ (if sign then sophiePlus u else sophieMinus u) := by
    cases sign
    · exact hMinus
    · exact hPlus
  rw [hSquare]
  rw [hScale] at hLimit
  have hcBound : c ≤ 5 := by omega
  calc
    _ ≤ 4 * (c * (if sign then plusBlock u else minusBlock u)) := Nat.mul_le_mul_left _ hLimit
    _ = (4 * c) * (if sign then plusBlock u else minusBlock u) := by rw [Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hcBound)

theorem sophie_shift_gt_80_times_cofactor {u : ℕ} (hu : 9823 ≤ u) :
    80 * (8 * (11 : ℕ) ^ 501 * 10 ^ 508) < (2 : ℕ) ^ ((u + 1) / 2) :=
  (by decide +kernel : 80 * (8 * (11 : ℕ) ^ 501 * 10 ^ 508) < (2 : ℕ) ^ 4912).trans_le
    (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))

/-- The two lower-weight factors have product smaller than their block. -/
theorem sophie_low_pair_product_lt {u c p q : ℕ} (hu : 9823 ≤ u) (hOdd : Odd u)
    (sign : Bool) (hc : c = 1 ∨ c = 5)
    (hScale : (if sign then sophiePlus u else sophieMinus u) =
      c * (if sign then plusBlock u else minusBlock u))
    (hp : p ≤ (10 : ℕ) ^ 512) (hq : q ≤ 2 * 11 ^ 498 * 10 ^ 508) :
    p * q < (if sign then plusBlock u else minusBlock u) := by
  have hLow : (2 : ℕ) ^ 4912 ≤ 2 ^ ((u + 1) / 2) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hPair := Nat.mul_le_mul_left 20 (Nat.mul_le_mul hp hq)
  have hChecked : 20 * ((10 : ℕ) ^ 512 * (2 * 11 ^ 498 * 10 ^ 508)) < ((2 : ℕ) ^ 4912) ^ 2 := by
    decide +kernel
  have hAll : 20 * (p * q) < 20 * (if sign then plusBlock u else minusBlock u) :=
    hPair.trans_lt (hChecked.trans_le
      ((Nat.pow_le_pow_left hLow 2).trans (square_le_twenty_times_block hu hOdd sign hc hScale)))
  exact Nat.lt_of_mul_lt_mul_left hAll

/-- A Sophie triple gives a large power in its remaining successor
and a small correction to the corresponding unnormalized block. -/
theorem sophie_triple_large_pow_and_correction {u c p q r j k l A D F cap W : ℕ}
    (hu : 9823 ≤ u) (hOdd : Odd u) (sign : Bool) (hc : c = 1 ∨ c = 5)
    (hScale : (if sign then sophiePlus u else sophieMinus u) =
      c * (if sign then plusBlock u else minusBlock u))
    (hTriple : (if sign then plusBlock u else minusBlock u) = p * q * r)
    (hWeights : j + k ≤ W) (hF : 0 < F) (hCap : A * D * F ≤ cap)
    (hShift : 80 * (8 * ((11 : ℕ) ^ W * cap)) < (2 : ℕ) ^ ((u + 1) / 2))
    (hp : p + 1 = 2 * 11 ^ j * A) (hq : q + 1 = 2 * 11 ^ k * D)
    (hr : r + 1 = 2 * 11 ^ l * F) :
    let H := (2 : ℕ) ^ ((u + 1) / 2)
    4 * H < (11 : ℕ) ^ l ∧ c * p * q < H ∧
      (11 : ℕ) ^ l ∣ (if sign then sophiePlus u else sophieMinus u) + c * p * q := by
  intro H
  let C := (11 : ℕ) ^ W * cap
  have hTwoPowers : (11 : ℕ) ^ (j + k) ≤ 11 ^ W :=
    Nat.pow_le_pow_right (by decide) hWeights
  have hDouble : A * D ≤ cap := (Nat.le_mul_of_pos_right _ hF).trans hCap
  have hPQ : p * q ≤ 4 * C := calc
    _ ≤ (p + 1) * (q + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    _ = 4 * (11 ^ (j + k) * (A * D)) := by rw [hp, hq, pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.mul_le_mul hTwoPowers hDouble)
  have hPQR : p * q * r ≤ (8 * C) * 11 ^ l := calc
    _ ≤ (p + 1) * (q + 1) * (r + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) (Nat.le_succ _)
    _ = (8 * (11 ^ (j + k) * (A * D * F))) * 11 ^ l := by rw [hp, hq, hr, pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (Nat.mul_le_mul hTwoPowers hCap))
  have hScaleH : 80 * (8 * C) < H := hShift
  have hBound : 4 * H < (11 : ℕ) ^ l := by
    by_contra! hL
    have hSquare : H ^ 2 ≤ 20 * (p * q * r) := by
      rw [← hTriple]
      exact square_le_twenty_times_block hu hOdd sign hc hScale
    have hOne : 20 * ((8 * C) * (4 * H)) = (80 * (8 * C)) * H := by ring
    have hPos : 0 < H := Nat.two_pow_pos _
    have hLimit : (80 * (8 * C)) * H < H ^ 2 := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_right hScaleH hPos
    have hAtMost : H ^ 2 ≤ 20 * ((8 * C) * (4 * H)) :=
      hSquare.trans ((Nat.mul_le_mul_left 20 hPQR).trans
        (Nat.mul_le_mul_left 20 (Nat.mul_le_mul_left (8 * C) hL)))
    rw [hOne] at hAtMost
    exact hLimit.not_ge hAtMost
  have hcBound : c ≤ 5 := by omega
  have hSmall : c * p * q < H := calc
    _ = c * (p * q) := by rw [Nat.mul_assoc]
    _ ≤ 5 * (4 * C) := Nat.mul_le_mul hcBound hPQ
    _ = (5 * 4) * C := (Nat.mul_assoc 5 4 C).symm
    _ ≤ (80 * 8) * C := Nat.mul_le_mul_right C (by decide)
    _ = 80 * (8 * C) := Nat.mul_assoc 80 8 C
    _ < _ := hScaleH
  have hDvd : (11 : ℕ) ^ l ∣ (if sign then sophiePlus u else sophieMinus u) + c * p * q := by
    have hEq : (if sign then sophiePlus u else sophieMinus u) + c * p * q =
        c * p * q * (r + 1) := by rw [hScale, hTriple]; ring
    rw [hEq, hr]
    exact (((dvd_refl ((11 : ℕ) ^ l)).mul_left 2).mul_right F).mul_left (c * p * q)
  exact ⟨hBound, hSmall, hDvd⟩

/-- The difference of the raw blocks is strictly between zero and the
common eleven power after adding both small corrections. -/
theorem sophie_triple_corrections_incompatible {u j k P Q : ℕ} (hu : 9823 ≤ u) :
    let H := (2 : ℕ) ^ ((u + 1) / 2)
    4 * H < (11 : ℕ) ^ j → 4 * H < (11 : ℕ) ^ k → P < H → Q < H →
    (11 : ℕ) ^ j ∣ sophiePlus u + P → (11 : ℕ) ^ k ∣ sophieMinus u + Q → False := by
  intro H hj hk hP hQ hPlus hMinus
  let d := (11 : ℕ) ^ min j k
  have hPower : 4 * H < d := by
    change 4 * H < (11 : ℕ) ^ min j k
    rcases le_total j k with h | h
    · simpa only [min_eq_left h] using hj
    · simpa only [min_eq_right h] using hk
  have hFirst : d ∣ sophiePlus u + P := (pow_dvd_pow 11 (min_le_left _ _)).trans hPlus
  have hSecond : d ∣ sophieMinus u + Q := (pow_dvd_pow 11 (min_le_right _ _)).trans hMinus
  have hDifference := Nat.dvd_sub hFirst hSecond
  have hEq : sophiePlus u = sophieMinus u + 2 * H := twice_shift_is_difference hu
  have hPos : 0 < sophiePlus u + P - (sophieMinus u + Q) := by omega
  have hSmall : sophiePlus u + P - (sophieMinus u + Q) < d := by omega
  exact hSmall.not_ge (Nat.le_of_dvd hPos hDifference)

#print axioms sophie_low_pair_product_lt
#print axioms sophie_triple_large_pow_and_correction
#print axioms sophie_triple_corrections_incompatible

end OMA.Erdos1052Z11NineSophieTripleDifference
