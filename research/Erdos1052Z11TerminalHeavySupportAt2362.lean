import Erdos1052Z11TerminalOddDataAt2362
import Erdos1052Z11ExteriorSuccessorOddSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TerminalHeavySupportAt2362

open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362 oddPartLimit2362)
open OMA.Erdos1052Z11TerminalOddDataAt2362 (eleven_terminal_odd_part_data_at_2362)
open OMA.Erdos1052Z11ExteriorSuccessorOddSupport
  (prime_divisor_filter_card_le_of_lt_pow prime_dvd_successor_iff_dvd_odd_part)
open private complement_le_of_dvd_add from Erdos1052Z11ElevenTerminalOddPart

set_option exponentiation.threshold 5000

/-- Passing to a larger binary weight increases the least positive correction
and increases the final divisor in the odd-part bound. -/
theorem odd_part_limit2362_le_of_weight_ge {u v : ℕ} (huv : u ≤ v)
    (hResidue : 0 < elevenSeed2362 % 2 ^ u) :
    0 < elevenSeed2362 % 2 ^ v ∧ oddPartLimit2362 v ≤ oddPartLimit2362 u := by
  let Y := elevenSeed2362
  let M := (2 : ℕ) ^ u
  let N := (2 : ℕ) ^ v
  change 0 < Y % M at hResidue
  change 0 < Y % N ∧
    (2 * Y / (N - Y % N) + 1) / N ≤ (2 * Y / (M - Y % M) + 1) / M
  have hM : 0 < M := Nat.pow_pos (by decide)
  have hN : 0 < N := Nat.pow_pos (by decide)
  have hMDvd : M ∣ N := pow_dvd_pow 2 huv
  have hResidueN : 0 < Y % N := by
    by_contra! hZero
    have hDvd : N ∣ Y := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    exact hResidue.ne' (Nat.mod_eq_zero_of_dvd (hMDvd.trans hDvd))
  have hCorrectionDvd : N ∣ Y + (N - Y % N) := by
    refine ⟨Y / N + 1, ?_⟩
    have hDiv := Nat.mod_add_div Y N
    have hRem := Nat.mod_lt Y hN
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hCorrection := complement_le_of_dvd_add hResidue (hMDvd.trans hCorrectionDvd)
  have hCorrectionPos : 0 < M - Y % M := Nat.sub_pos_of_lt (Nat.mod_lt Y hM)
  have hNumer : 2 * Y / (N - Y % N) + 1 ≤ 2 * Y / (M - Y % M) + 1 :=
    Nat.succ_le_succ (Nat.div_le_div_left hCorrection hCorrectionPos)
  have hMN : M ≤ N := Nat.le_of_dvd hN hMDvd
  exact ⟨hResidueN, (Nat.div_le_div_right hNumer).trans (Nat.div_le_div_left hMN hM)⟩

/-- One exact calculation at the lower endpoint bounds every larger weight. -/
theorem odd_part_limit_cap_at_2362 {w : ℕ} (hw : 3995 ≤ w) :
    0 < elevenSeed2362 % 2 ^ w ∧
      oddPartLimit2362 w ≤ 73743622687695456138006480672450173486484170086073067 := by
  have h3995 : 0 < elevenSeed2362 % 2 ^ 3995 ∧
      oddPartLimit2362 3995 ≤ 73743622687695456138006480672450173486484170086073067 := by
    decide +kernel
  obtain ⟨hResidue, hCap⟩ := odd_part_limit2362_le_of_weight_ge hw h3995.1
  exact ⟨hResidue, hCap.trans h3995.2⟩

/-- A terminal with weight at least 3995 can supply at most one prime
above the heavy-exterior floor. -/
theorem eleven_terminal_supplies_at_most_one_heavy_at_2362 {r y : ℕ} {U : Finset ℕ}
    (hr : 2 ≤ r) (hry : r < y) (hrDiv : r ∣ y + 1) (hySeed : y ∣ elevenSeed2362)
    (hw : 3995 ≤ padicValNat 2 (r + 1))
    (hPrime : ∀ p ∈ U, p.Prime) (hFloor : ∀ p ∈ U, 299581489507062026525588062207 ≤ p) :
    (U.filter (fun p => p ∣ r + 1)).card ≤ 1 := by
  obtain ⟨hResidue, hCap⟩ := odd_part_limit_cap_at_2362 hw
  obtain ⟨q, hPow, hQPos, hQLimit⟩ :=
    eleven_terminal_odd_part_data_at_2362 hr hry hrDiv hySeed hResidue
  have hQLt : q < (299581489507062026525588062207 : ℕ) ^ 2 :=
    hQLimit.trans_lt (hCap.trans_lt (by decide +kernel))
  have hFilter : U.filter (fun p => p ∣ r + 1) = U.filter (fun p => p ∣ q) :=
    Finset.filter_congr fun p hp =>
      prime_dvd_successor_iff_dvd_odd_part (hPrime p hp)
        (ne_of_gt ((by decide : (2 : ℕ) < 299581489507062026525588062207).trans_le (hFloor p hp))) hPow
  rw [hFilter]
  exact prime_divisor_filter_card_le_of_lt_pow (k := 1) hPrime hFloor hQPos hQLt

#print axioms odd_part_limit2362_le_of_weight_ge
#print axioms odd_part_limit_cap_at_2362
#print axioms eleven_terminal_supplies_at_most_one_heavy_at_2362

end OMA.Erdos1052Z11TerminalHeavySupportAt2362
