import Erdos1052Z11NearBinaryPrimeWindowCountLow
import Erdos1052Z11NearBinaryPrimeWindowCountMiddle
import Erdos1052Z11NearBinaryPrimeWindowCountHigh
import Erdos1052Z11NearBinaryExcludedPrimeWindow
import Erdos1052Z11NearNineBinarySmallDivisorExclusions
import Erdos1052Z11NearSingleElevenRefinedAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearNineBinaryRemainingWindow

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck
  (nearBinaryPrimeIndexRange mem_near_binary_prime_index_range near_binary_prime_index_range_nodup)
open OMA.Erdos1052Z11NearBinaryPrimeWindowCounts
  (near_binary_prime_window_count_low near_binary_prime_window_count_middle near_binary_prime_window_count_high)
open OMA.Erdos1052Z11NearBinaryExcludedPrimeWindow (near_binary_excluded_index_is_prime)
open OMA.Erdos1052Z11NearNineBinarySmallDivisorExclusions
  (excludedNearBinaryHalfIndices excluded_near_binary_half_indices_size
    core45_near_nine_binary_half_avoids_small_divisor_rows)
open private length_of_three_ranges from Erdos1052Z11NearNineSingleElevenFactorAtTwenty
open private finset_difference_card_of_list_lengths from Erdos1052Z11NearSingleElevenRefinedAtTwenty

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

private def binaryPrimeWindow : List ℕ :=
  nearBinaryPrimeIndexRange 2503 35000 ++
    (nearBinaryPrimeIndexRange 37503 35000 ++ nearBinaryPrimeIndexRange 72503 34333)

private theorem range_append (start left right : ℕ) :
    nearBinaryPrimeIndexRange start left ++ nearBinaryPrimeIndexRange (start + left) right =
      nearBinaryPrimeIndexRange start (left + right) := by
  unfold nearBinaryPrimeIndexRange
  rw [← List.filter_append, List.range'_append_1]

private theorem window_join (start first second third middle last size : ℕ)
    (hMiddle : start + first = middle) (hLast : middle + second = last)
    (hSize : first + (second + third) = size) :
    nearBinaryPrimeIndexRange start first ++
      (nearBinaryPrimeIndexRange middle second ++ nearBinaryPrimeIndexRange last third) =
        nearBinaryPrimeIndexRange start size := by
  rw [← hLast, range_append middle second third, ← hMiddle,
    range_append start first (second + third), hSize]

private theorem window_eq_range : binaryPrimeWindow = nearBinaryPrimeIndexRange 2503 104333 :=
  window_join 2503 35000 35000 34333 37503 72503 104333 rfl rfl rfl

private theorem window_nodup : binaryPrimeWindow.Nodup :=
  (congrArg List.Nodup window_eq_range).mpr (near_binary_prime_index_range_nodup 2503 104333)

private theorem window_length : binaryPrimeWindow.length = 9815 :=
  length_of_three_ranges
    (A := nearBinaryPrimeIndexRange 2503 35000)
    (B := nearBinaryPrimeIndexRange 37503 35000)
    (C := nearBinaryPrimeIndexRange 72503 34333)
    near_binary_prime_window_count_low near_binary_prime_window_count_middle
    near_binary_prime_window_count_high

private theorem mem_window {s : ℕ} (hLo : 2503 ≤ s) (hHi : s ≤ 106835) (hPrime : s.Prime) :
    s ∈ binaryPrimeWindow :=
  (congrArg (fun window : List ℕ => s ∈ window) window_eq_range).mpr
    ((mem_near_binary_prime_index_range (start := 2503) (length := 104333) hHi).mpr
      ⟨hLo,by omega,hPrime⟩)

private theorem checked_indices_in_window : excludedNearBinaryHalfIndices.toFinset ⊆ binaryPrimeWindow.toFinset := by
  intro s hs
  obtain ⟨hLo,hHi,hPrime⟩ := near_binary_excluded_index_is_prime (List.mem_toFinset.mp hs)
  exact List.mem_toFinset.mpr (mem_window hLo hHi hPrime)

/-- The prime binary half-indices left after the checked direct-divisor obstructions. -/
def nearBinaryRemainingCandidates : Finset ℕ :=
  binaryPrimeWindow.toFinset \ excludedNearBinaryHalfIndices.toFinset

theorem near_binary_remaining_candidates_card : nearBinaryRemainingCandidates.card = 3565 :=
  finset_difference_card_of_list_lengths (A := binaryPrimeWindow) (B := excludedNearBinaryHalfIndices)
    (a := 9815) (b := 6250) checked_indices_in_window window_nodup
    excluded_near_binary_half_indices_size.2 window_length excluded_near_binary_half_indices_size.1

/-- The binary half-index of the close nine-large profile belongs to the certified remaining set. -/
theorem core45_near_nine_binary_half_in_remaining_window {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 → padicValNat 2 n / 2 ∈ nearBinaryRemainingCandidates := by
  intro P T G hCount hNine
  obtain ⟨⟨hPrime,hLo,hHi⟩,hNo⟩ :=
    core45_near_nine_binary_half_avoids_small_divisor_rows h hS hm4 he4 hb hCore hc hcD hCount hNine
  apply Finset.mem_sdiff.mpr
  exact ⟨List.mem_toFinset.mpr (mem_window hLo hHi hPrime), fun hh => hNo (List.mem_toFinset.mp hh)⟩

#print axioms near_binary_remaining_candidates_card
#print axioms core45_near_nine_binary_half_in_remaining_window

end OMA.Erdos1052Z11NearNineBinaryRemainingWindow
