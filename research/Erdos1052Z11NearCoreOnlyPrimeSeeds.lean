import Erdos1052Z11NearCoreOnlyPrimeSeedRowsJ00
import Erdos1052Z11NearCoreOnlyPrimeSeedRowsJ02
import Erdos1052Z11NearCoreOnlyPrimeSeedRowsLow
import Erdos1052Z11NearCoreOnlyPrimeSeedRowsMid
import Erdos1052Z11NearCoreOnlyPrimeSeedRowsHigh

namespace OMA.Erdos1052Z11NearCoreOnlyPrimeSeeds

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearLastSmallCoreMultipliers (nearLastSmallMultipliersAtPower)
open OMA.Erdos1052Z11NearPrimeSeedsCheck (nearPrimeSeedsCheck)
open OMA.Erdos1052Z11NearCoreOnlyPrimeSeedsData

private theorem even_row_checked {j : ℕ} (hj : j ≤ 42) (hEven : j % 2 = 0) :
    (primeSeedMultipliers j).all (fun m => nearPrimeSeedsCheck (m - 1)) = true := by
  have hjEq : j = 2 * (j / 2) := by omega
  have hjIndex : j / 2 < 22 := by omega
  obtain ⟨i, hi⟩ : ∃ i < 22, j = 2 * i := ⟨j / 2, hjIndex, hjEq⟩
  rw [hi.2]
  have hiLo : 0 ≤ i := Nat.zero_le i
  have hiHi : i < 22 := hi.1
  interval_cases i
  · exact prime_seed_row_00
  · exact prime_seed_row_02
  · exact prime_seed_row_04
  · exact prime_seed_row_06
  · exact prime_seed_row_08
  · exact prime_seed_row_10
  · exact prime_seed_row_12
  · exact prime_seed_row_14
  · exact prime_seed_row_16
  · exact prime_seed_row_18
  · exact prime_seed_row_20
  · exact prime_seed_row_22
  · exact prime_seed_row_24
  · exact prime_seed_row_26
  · exact prime_seed_row_28
  · exact prime_seed_row_30
  · exact prime_seed_row_32
  · exact prime_seed_row_34
  · exact prime_seed_row_36
  · exact prime_seed_row_38
  · exact prime_seed_row_40
  · exact prime_seed_row_42

/-- A last small exterior whose successor uses only core factors cannot divide
either seed at a prime half-index in the window. -/
theorem near_core_only_last_small_not_dvd_prime_seed {b c j x t a : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hj : j ≤ 42) (hEven : j % 2 = 0)
    (hx : x.Prime) (hxLo : 25364273089539473407 ≤ x) (hxHi : x ≤ 10 ^ 45 - 36)
    (ht : t.Prime) (htLo : 191 ≤ t) (htHi : t ≤ 245817) (ha : a = 2 ∨ a = 11)
    (hMul : x + 1 ∈ nearLastSmallMultipliersAtPower b c j) : ¬ x ∣ a ^ (2 * t) + 1 := by
  exact near_core_only_last_small_not_dvd_prime_seed_of_row (even_row_checked hj hEven)
    hb hc hx hxLo hxHi ht htLo htHi ha hMul

#print axioms near_core_only_last_small_not_dvd_prime_seed

end OMA.Erdos1052Z11NearCoreOnlyPrimeSeeds
