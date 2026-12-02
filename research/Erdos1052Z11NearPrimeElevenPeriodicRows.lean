import Erdos1052Z11NearElevenSuccessorRows
import Erdos1052OddIndexPowerDivisibility
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.BinaryRec

namespace OMA.Erdos1052Z11NearPrimeElevenPeriodicRows

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck eleven_successor_row_sound)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)

set_option Elab.async false
set_option maxRecDepth 11000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 4000

private def witnessBlock0 : List (ℕ × ℕ × ℕ) :=
  [(29, 14, 5), (53, 13, 3), (73, 36, 5), (137, 34, 3), (47, 23, 14),
   (103, 51, 7), (433, 108, 85), (149, 74, 5), (1231, 41, 30), (139, 69, 20)]

private def witnessBlock1 : List (ℕ × ℕ × ℕ) :=
  [(521, 130, 49), (233, 116, 17), (223, 111, 16), (317, 79, 61), (307, 153, 19),
   (167, 83, 79), (293, 146, 69), (179, 89, 77), (859, 143, 125), (283, 141, 98)]

private def witnessBlock2 : List (ℕ × ℕ × ℕ) :=
  [(227, 113, 98), (929, 232, 13), (367, 183, 173), (593, 296, 207), (263, 131, 44),
   (1123, 187, 113), (1993, 332, 97), (347, 173, 164), (1009, 504, 373), (1409, 352, 229)]

private def witnessBlock3 : List (ℕ × ℕ × ℕ) :=
  [(653, 163, 4), (619, 309, 134), (383, 191, 49), (587, 293, 105), (659, 329, 76),
   (503, 251, 169), (809, 404, 215), (787, 393, 323), (6491, 295, 201), (479, 239, 47)]

private def witnessBlock4 : List (ℕ × ℕ × ℕ) :=
  [(607, 303, 164), (739, 369, 319), (1861, 930, 29), (2777, 347, 133), (8737, 1092, 625),
   (4057, 507, 448), (5701, 475, 467), (3733, 311, 132), (1163, 581, 216), (5441, 544, 415)]

private def witnessBlock5 : List (ℕ × ℕ × ℕ) :=
  [(487, 243, 32), (827, 413, 136), (2011, 1005, 73), (683, 341, 141), (839, 419, 144),
   (1259, 629, 329), (887, 443, 235), (1567, 783, 268), (1901, 475, 371), (3877, 969, 290)]

private def witnessBlock6 : List (ℕ × ℕ × ℕ) :=
  [(8009, 2002, 599), (563, 281, 239), (1277, 319, 307), (1493, 746, 489), (1913, 956, 481),
   (4177, 2088, 1879), (719, 359, 253), (1019, 509, 145), (1667, 833, 706), (1733, 866, 37)]

private def witnessBlock7 : List (ℕ × ℕ × ℕ) :=
  [(1151, 575, 9), (1511, 755, 257), (2089, 1044, 325), (3389, 847, 783), (4423, 737, 388),
   (6637, 553, 431), (8233, 2058, 1451), (1663, 831, 374), (1997, 998, 827), (2287, 1143, 577)]

/-- Small primes with a period and a residue forcing divisibility of the seed successor. -/
def nearPrimeElevenPeriodicRows : List (ℕ × ℕ × ℕ) :=
  witnessBlock0 ++ witnessBlock1 ++ witnessBlock2 ++ witnessBlock3 ++ witnessBlock4 ++ witnessBlock5 ++ witnessBlock6 ++ witnessBlock7

private def powMod (base modulus exponent : ℕ) : ℕ :=
  Nat.binaryRec (1 % modulus)
    (fun bit _ residue =>
      if bit then (residue * residue * base) % modulus
      else (residue * residue) % modulus) exponent

private theorem powMod_eq (base modulus exponent : ℕ) :
    powMod base modulus exponent = base ^ exponent % modulus := by
  induction exponent using Nat.binaryRec with
  | zero => simp [powMod]
  | bit bit exponent ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq (zero := 1 % modulus)
      (bit := fun bit _ residue =>
        if bit then (residue * residue * base) % modulus
        else (residue * residue) % modulus) bit exponent
      (Or.inl (by simp)), ih]
    cases bit
    · rw [show exponent.bit false = exponent + exponent by simp [Nat.bit, Nat.two_mul], pow_add]
      simp [Nat.mod_mul_mod]
    · rw [show exponent.bit true = exponent + exponent + 1 by simp [Nat.bit, Nat.two_mul],
        pow_succ, pow_add]
      simp only [if_true]
      simp [Nat.mul_mod]

private def validPeriodicRow : ℕ × ℕ × ℕ → Prop
  | (q,d,a) => 1 < q ∧ q < 907039141 ∧ q % 2 = 1 ∧ q % 11 ≠ 0 ∧ Nat.Coprime 122 q ∧
      powMod 121 q d = 1 ∧ (powMod 121 q a + 123) % q = 0

private instance (row : ℕ × ℕ × ℕ) : Decidable (validPeriodicRow row) := by
  rcases row with ⟨q,d,a⟩
  unfold validPeriodicRow
  infer_instance

private theorem periodic_rows_valid : ∀ row ∈ nearPrimeElevenPeriodicRows, validPeriodicRow row := by
  have h0 : witnessBlock0.all (fun row => decide (validPeriodicRow row)) = true := by
    decide +kernel
  have h1 : witnessBlock1.all (fun row => decide (validPeriodicRow row)) = true := by
    decide +kernel
  have h2 : witnessBlock2.all (fun row => decide (validPeriodicRow row)) = true := by
    decide +kernel
  have h3 : witnessBlock3.all (fun row => decide (validPeriodicRow row)) = true := by
    decide +kernel
  have h4 : witnessBlock4.all (fun row => decide (validPeriodicRow row)) = true := by
    decide +kernel
  have h5 : witnessBlock5.all (fun row => decide (validPeriodicRow row)) = true := by
    decide +kernel
  have h6 : witnessBlock6.all (fun row => decide (validPeriodicRow row)) = true := by
    decide +kernel
  have h7 : witnessBlock7.all (fun row => decide (validPeriodicRow row)) = true := by
    decide +kernel
  have hAll : nearPrimeElevenPeriodicRows.all (fun row => decide (validPeriodicRow row)) = true := by
    simp only [nearPrimeElevenPeriodicRows, List.all_append, h0, h1, h2, h3, h4, h5, h6, h7, Bool.true_and]
  intro row hRow
  exact of_decide_eq_true (List.all_eq_true.mp hAll row hRow)

/-- Each listed residue class forces a forbidden prime divisor of the successor
of the normalized eleven seed, once the half-index is odd. -/
theorem prime_eleven_successor_of_periodic_row {t q d a : ℕ}
    (hRow : (q,d,a) ∈ nearPrimeElevenPeriodicRows)
    (ht : Odd t) (hMod : t % d = a) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 11 ∧ p < 907039141 ∧
      p ∣ ((1 + 11 ^ (2 * t)) / 122) + 1 := by
  obtain ⟨hqLo,hqHi,hqOdd,hqModEleven,hCoprime,hPeriodCheck,hResidueCheck⟩ :=
    periodic_rows_valid (q,d,a) hRow
  have hPeriod : (121 : ℕ) ^ d ≡ 1 [MOD q] := by
    rw [Nat.ModEq, ← powMod_eq, hPeriodCheck, Nat.mod_eq_of_lt hqLo]
  have hResidue : ((121 : ℕ) ^ a + 123) % q = 0 := by
    simpa [powMod_eq, Nat.mod_add_mod] using hResidueCheck
  have hPow : (121 : ℕ) ^ t ≡ 121 ^ a [MOD q] := calc
    (121 : ℕ) ^ t = 121 ^ (t % d + d * (t / d)) := by rw [Nat.mod_add_div]
    _ = 121 ^ (t % d) * (121 ^ d) ^ (t / d) := by rw [pow_add,pow_mul]
    _ ≡ 121 ^ (t % d) * 1 ^ (t / d) [MOD q] := (hPeriod.pow _).mul_left _
    _ = 121 ^ a := by rw [hMod,one_pow,mul_one]
  have hNat : (11 : ℕ) ^ (2 * t) = 121 ^ t := by rw [pow_mul]; rfl
  have hqDvd : q ∣ (11 : ℕ) ^ (2 * t) + 123 := by
    rw [hNat, Nat.dvd_iff_mod_eq_zero]
    have hResid := hPow.add_right 123
    change ((121 : ℕ) ^ t + 123) % q = (121 ^ a + 123) % q at hResid
    exact hResid.trans hResidue
  have htFour : 2 * t % 4 = 2 := by have := Nat.odd_iff.mp ht; omega
  have h122 : 122 ∣ (11 : ℕ) ^ (2 * t) + 123 := by
    rw [show (123 : ℕ) = 1 + 122 by decide, ← Nat.add_assoc]
    exact dvd_add ((by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index htFour (by decide : Odd 1) (one_dvd _))) (dvd_refl _)
  have hDvd := hCoprime.mul_dvd_of_dvd_of_dvd h122 hqDvd
  have hqEleven : q ≠ 11 := by
    rintro rfl
    exact hqModEleven (by decide)
  have hCheck : elevenSuccessorRowCheck t q = true := by
    unfold elevenSuccessorRowCheck
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hqHi,hqOdd,hqEleven⟩,
      decide_eq_true (Nat.mod_eq_zero_of_dvd hDvd)⟩
  have hpDvd := Nat.minFac_dvd q
  have hpTwo : q.minFac ≠ 2 := by
    intro hp
    rw [hp, Nat.dvd_iff_mod_eq_zero, hqOdd] at hpDvd
    omega
  have hpEleven : q.minFac ≠ 11 := by
    intro hp
    rw [hp, Nat.dvd_iff_mod_eq_zero] at hpDvd
    exact hqModEleven hpDvd
  exact ⟨q.minFac, Nat.minFac_prime (by omega), hpTwo, hpEleven,
    lt_of_le_of_lt (Nat.le_of_dvd (by omega) hpDvd) hqHi,
    hpDvd.trans (eleven_successor_row_sound hCheck).2.2.2⟩

#print axioms prime_eleven_successor_of_periodic_row

end OMA.Erdos1052Z11NearPrimeElevenPeriodicRows
