import Erdos1052Z11NineSingleElevenExtraPeriodicRows
import Erdos1052Z11NearBinaryPrimeWindowCheck
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSingleElevenExtraPeriodicRows

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck eleven_successor_row_sound)
open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck
  (nearBinaryPrimeIndexPass near_binary_prime_index_pass_iff)
open private powMod powMod_eq from Erdos1052Z11NearPrimeElevenPeriodicRows

set_option Elab.async false
set_option maxRecDepth 17000
set_option maxHeartbeats 12000000

private def validPeriodicRow : ℕ × ℕ × ℕ → Prop
  | (q,d,a) => q ≤ 20000 ∧ nearBinaryPrimeIndexPass q = true ∧ q % 2 = 1 ∧ q ≠ 11 ∧
      0 < d ∧ a < d ∧
      powMod 121 (122 * q) d = 1 ∧ (powMod 121 (122 * q) a + 123) % (122 * q) = 0

private instance (row : ℕ × ℕ × ℕ) : Decidable (validPeriodicRow row) := by
  rcases row with ⟨q,d,a⟩
  unfold validPeriodicRow
  infer_instance

private def check (row : ℕ × ℕ × ℕ) : Bool := decide (validPeriodicRow row)

private theorem checked_append {left right : List (ℕ × ℕ × ℕ)}
    (hLeft : left.all check = true) (hRight : right.all check = true) :
    (left ++ right).all check = true := by
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨hLeft,hRight⟩

private theorem checked00 : periodicRows00.all check = true := by
  decide +kernel

private theorem checked01 : periodicRows01.all check = true := by
  decide +kernel

private theorem checked02 : periodicRows02.all check = true := by
  decide +kernel

private theorem checked03 : periodicRows03.all check = true := by
  decide +kernel

private theorem checked04 : periodicRows04.all check = true := by
  decide +kernel

private theorem checked05 : periodicRows05.all check = true := by
  decide +kernel

private theorem checked06 : periodicRows06.all check = true := by
  decide +kernel

private theorem checked07 : periodicRows07.all check = true := by
  decide +kernel

private theorem checked08 : periodicRows08.all check = true := by
  decide +kernel

private theorem checked09 : periodicRows09.all check = true := by
  decide +kernel

private theorem checked10 : periodicRows10.all check = true := by
  decide +kernel

private theorem checked11 : periodicRows11.all check = true := by
  decide +kernel

private theorem checked12 : periodicRows12.all check = true := by
  decide +kernel

private theorem checkedThrough01 :
    (periodicRows00 ++ periodicRows01).all check = true :=
  checked_append (left := periodicRows00) (right := periodicRows01)
    checked00 checked01

private theorem checkedThrough02 :
    (periodicRows00 ++ periodicRows01 ++ periodicRows02).all check = true :=
  checked_append (left := periodicRows00 ++ periodicRows01) (right := periodicRows02)
    checkedThrough01 checked02

private theorem checkedThrough03 :
    (periodicRows00 ++ periodicRows01 ++ periodicRows02 ++ periodicRows03).all check = true :=
  checked_append (left := periodicRows00 ++ periodicRows01 ++ periodicRows02) (right := periodicRows03)
    checkedThrough02 checked03

private theorem checkedThrough04 :
    (periodicRows00 ++ periodicRows01 ++ periodicRows02 ++ periodicRows03 ++ periodicRows04).all check = true :=
  checked_append (left := periodicRows00 ++ periodicRows01 ++ periodicRows02 ++ periodicRows03) (right := periodicRows04)
    checkedThrough03 checked04

private theorem checkedThrough05 :
    (periodicRows00 ++ periodicRows01 ++ periodicRows02 ++ periodicRows03 ++ periodicRows04 ++ periodicRows05).all check = true :=
  checked_append (left := periodicRows00 ++ periodicRows01 ++ periodicRows02 ++ periodicRows03 ++ periodicRows04) (right := periodicRows05)
    checkedThrough04 checked05

private theorem checkedThrough06 :
    (periodicRows00 ++ periodicRows01 ++ periodicRows02 ++ periodicRows03 ++ periodicRows04 ++ periodicRows05 ++ periodicRows06).all check = true :=
  checked_append (left := periodicRows00 ++ periodicRows01 ++ periodicRows02 ++ periodicRows03 ++ periodicRows04 ++ periodicRows05) (right := periodicRows06)
    checkedThrough05 checked06

private theorem checkedThrough07 :
    (periodicRows00 ++ periodicRows01 ++ periodicRows02 ++ periodicRows03 ++ periodicRows04 ++ periodicRows05 ++ periodicRows06 ++ periodicRows07).all check = true :=
  checked_append (left := periodicRows00 ++ periodicRows01 ++ periodicRows02 ++ periodicRows03 ++ periodicRows04 ++ periodicRows05 ++ periodicRows06) (right := periodicRows07)
    checkedThrough06 checked07

private theorem checkedThrough08 :
    (periodicRows00 ++ periodicRows01 ++ periodicRows02 ++ periodicRows03 ++ periodicRows04 ++ periodicRows05 ++ periodicRows06 ++ periodicRows07 ++ periodicRows08).all check = true :=
  checked_append (left := periodicRows00 ++ periodicRows01 ++ periodicRows02 ++ periodicRows03 ++ periodicRows04 ++ periodicRows05 ++ periodicRows06 ++ periodicRows07) (right := periodicRows08)
    checkedThrough07 checked08

private theorem checkedThrough09 :
    (periodicRows00 ++ periodicRows01 ++ periodicRows02 ++ periodicRows03 ++ periodicRows04 ++ periodicRows05 ++ periodicRows06 ++ periodicRows07 ++ periodicRows08 ++ periodicRows09).all check = true :=
  checked_append (left := periodicRows00 ++ periodicRows01 ++ periodicRows02 ++ periodicRows03 ++ periodicRows04 ++ periodicRows05 ++ periodicRows06 ++ periodicRows07 ++ periodicRows08) (right := periodicRows09)
    checkedThrough08 checked09

private theorem checkedThrough10 :
    (periodicRows00 ++ periodicRows01 ++ periodicRows02 ++ periodicRows03 ++ periodicRows04 ++ periodicRows05 ++ periodicRows06 ++ periodicRows07 ++ periodicRows08 ++ periodicRows09 ++ periodicRows10).all check = true :=
  checked_append (left := periodicRows00 ++ periodicRows01 ++ periodicRows02 ++ periodicRows03 ++ periodicRows04 ++ periodicRows05 ++ periodicRows06 ++ periodicRows07 ++ periodicRows08 ++ periodicRows09) (right := periodicRows10)
    checkedThrough09 checked10

private theorem checkedThrough11 :
    (periodicRows00 ++ periodicRows01 ++ periodicRows02 ++ periodicRows03 ++ periodicRows04 ++ periodicRows05 ++ periodicRows06 ++ periodicRows07 ++ periodicRows08 ++ periodicRows09 ++ periodicRows10 ++ periodicRows11).all check = true :=
  checked_append (left := periodicRows00 ++ periodicRows01 ++ periodicRows02 ++ periodicRows03 ++ periodicRows04 ++ periodicRows05 ++ periodicRows06 ++ periodicRows07 ++ periodicRows08 ++ periodicRows09 ++ periodicRows10) (right := periodicRows11)
    checkedThrough10 checked11

private theorem checkedThrough12 :
    (periodicRows00 ++ periodicRows01 ++ periodicRows02 ++ periodicRows03 ++ periodicRows04 ++ periodicRows05 ++ periodicRows06 ++ periodicRows07 ++ periodicRows08 ++ periodicRows09 ++ periodicRows10 ++ periodicRows11 ++ periodicRows12).all check = true :=
  checked_append (left := periodicRows00 ++ periodicRows01 ++ periodicRows02 ++ periodicRows03 ++ periodicRows04 ++ periodicRows05 ++ periodicRows06 ++ periodicRows07 ++ periodicRows08 ++ periodicRows09 ++ periodicRows10 ++ periodicRows11) (right := periodicRows12)
    checkedThrough11 checked12

private theorem periodic_rows_valid {row : ℕ × ℕ × ℕ} (hRow : row ∈ elevenExtraPeriodicRows) :
    validPeriodicRow row :=
  of_decide_eq_true (List.all_eq_true.mp checkedThrough12 row hRow)

/-- Matching a checked class gives a prime divisor of the normalized successor.
The modulus includes 122, which allows the row with q = 61. -/
theorem eleven_extra_successor_of_periodic_row {t q d a : ℕ}
    (hRow : (q,d,a) ∈ elevenExtraPeriodicRows) (hMod : t % d = a) :
    q.Prime ∧ q ≠ 2 ∧ q ≠ 11 ∧ q < 907039141 ∧
      q ∣ ((1 + 11 ^ (2 * t)) / 122) + 1 := by
  obtain ⟨hqBound,hqTest,hqOdd,hqEleven,_,_,hPeriodCheck,hResidueCheck⟩ :=
    periodic_rows_valid hRow
  have hqPrime := (near_binary_prime_index_pass_iff (show q ≤ 106835 by omega)).mp hqTest
  have hqHi : q < 907039141 := by omega
  let modulus := 122 * q
  have hModulus : 1 < modulus :=
    (show 1 < 122 * 2 by decide).trans_le (Nat.mul_le_mul_left _ hqPrime.two_le)
  have hPeriod : (121 : ℕ) ^ d ≡ 1 [MOD modulus] := by
    rw [Nat.ModEq, ← powMod_eq, hPeriodCheck, Nat.mod_eq_of_lt hModulus]
  have hResidue : ((121 : ℕ) ^ a + 123) % modulus = 0 := by
    simpa only [powMod_eq, Nat.mod_add_mod] using hResidueCheck
  have hPow : (121 : ℕ) ^ t ≡ 121 ^ a [MOD modulus] := calc
    (121 : ℕ) ^ t = 121 ^ (t % d + d * (t / d)) := by rw [Nat.mod_add_div]
    _ = 121 ^ (t % d) * (121 ^ d) ^ (t / d) := by rw [pow_add,pow_mul]
    _ ≡ 121 ^ (t % d) * 1 ^ (t / d) [MOD modulus] := (hPeriod.pow _).mul_left _
    _ = 121 ^ a := by rw [hMod,one_pow,mul_one]
  have hNat : (11 : ℕ) ^ (2 * t) = 121 ^ t := by rw [pow_mul]; rfl
  have hScaled : ((11 : ℕ) ^ (2 * t) + 123) % modulus = 0 := by
    rw [hNat]
    have hForward := hPow.add_right 123
    change ((121 : ℕ) ^ t + 123) % modulus = (121 ^ a + 123) % modulus at hForward
    exact hForward.trans hResidue
  have hCheck : elevenSuccessorRowCheck t q = true := by
    unfold elevenSuccessorRowCheck
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hqHi,hqOdd,hqEleven⟩,decide_eq_true hScaled⟩
  exact ⟨hqPrime,by omega,hqEleven,hqHi,(eleven_successor_row_sound hCheck).2.2.2⟩

#print axioms eleven_extra_successor_of_periodic_row

end OMA.Erdos1052Z11NineSingleElevenExtraPeriodicRows
