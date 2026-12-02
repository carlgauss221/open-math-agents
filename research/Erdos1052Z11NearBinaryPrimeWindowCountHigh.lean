import Erdos1052Z11NearBinaryPrimeWindowCheck

namespace OMA.Erdos1052Z11NearBinaryPrimeWindowCounts

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck
  (nearBinaryPrimeIndexRange nearBinaryPrimeIndexRange_length_add)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

private theorem block00 : (nearBinaryPrimeIndexRange 72503 1000).length = 85 := by
  decide +kernel

private theorem block01 : (nearBinaryPrimeIndexRange 73503 1000).length = 90 := by
  decide +kernel

private theorem block02 : (nearBinaryPrimeIndexRange 74503 1000).length = 88 := by
  decide +kernel

private theorem block03 : (nearBinaryPrimeIndexRange 75503 1000).length = 90 := by
  decide +kernel

private theorem block04 : (nearBinaryPrimeIndexRange 76503 1000).length = 88 := by
  decide +kernel

private theorem block05 : (nearBinaryPrimeIndexRange 77503 1000).length = 89 := by
  decide +kernel

private theorem block06 : (nearBinaryPrimeIndexRange 78503 1000).length = 87 := by
  decide +kernel

private theorem block07 : (nearBinaryPrimeIndexRange 79503 1000).length = 90 := by
  decide +kernel

private theorem block08 : (nearBinaryPrimeIndexRange 80503 1000).length = 91 := by
  decide +kernel

private theorem block09 : (nearBinaryPrimeIndexRange 81503 1000).length = 95 := by
  decide +kernel

private theorem block10 : (nearBinaryPrimeIndexRange 82503 1000).length = 87 := by
  decide +kernel

private theorem block11 : (nearBinaryPrimeIndexRange 83503 1000).length = 85 := by
  decide +kernel

private theorem block12 : (nearBinaryPrimeIndexRange 84503 1000).length = 84 := by
  decide +kernel

private theorem block13 : (nearBinaryPrimeIndexRange 85503 1000).length = 91 := by
  decide +kernel

private theorem block14 : (nearBinaryPrimeIndexRange 86503 1000).length = 80 := by
  decide +kernel

private theorem block15 : (nearBinaryPrimeIndexRange 87503 1000).length = 85 := by
  decide +kernel

private theorem block16 : (nearBinaryPrimeIndexRange 88503 1000).length = 89 := by
  decide +kernel

private theorem block17 : (nearBinaryPrimeIndexRange 89503 1000).length = 95 := by
  decide +kernel

private theorem block18 : (nearBinaryPrimeIndexRange 90503 1000).length = 87 := by
  decide +kernel

private theorem block19 : (nearBinaryPrimeIndexRange 91503 1000).length = 87 := by
  decide +kernel

private theorem block20 : (nearBinaryPrimeIndexRange 92503 1000).length = 95 := by
  decide +kernel

private theorem block21 : (nearBinaryPrimeIndexRange 93503 1000).length = 83 := by
  decide +kernel

private theorem block22 : (nearBinaryPrimeIndexRange 94503 1000).length = 93 := by
  decide +kernel

private theorem block23 : (nearBinaryPrimeIndexRange 95503 1000).length = 89 := by
  decide +kernel

private theorem block24 : (nearBinaryPrimeIndexRange 96503 1000).length = 81 := by
  decide +kernel

private theorem block25 : (nearBinaryPrimeIndexRange 97503 1000).length = 83 := by
  decide +kernel

private theorem block26 : (nearBinaryPrimeIndexRange 98503 1000).length = 88 := by
  decide +kernel

private theorem block27 : (nearBinaryPrimeIndexRange 99503 1000).length = 86 := by
  decide +kernel

private theorem block28 : (nearBinaryPrimeIndexRange 100503 1000).length = 87 := by
  decide +kernel

private theorem block29 : (nearBinaryPrimeIndexRange 101503 1000).length = 94 := by
  decide +kernel

private theorem block30 : (nearBinaryPrimeIndexRange 102503 1000).length = 76 := by
  decide +kernel

private theorem block31 : (nearBinaryPrimeIndexRange 103503 1000).length = 86 := by
  decide +kernel

private theorem block32 : (nearBinaryPrimeIndexRange 104503 1000).length = 88 := by
  decide +kernel

private theorem block33 : (nearBinaryPrimeIndexRange 105503 1000).length = 88 := by
  decide +kernel

private theorem block34 : (nearBinaryPrimeIndexRange 106503 333).length = 30 := by
  decide +kernel

private theorem near_binary_prime_window_count_highLeftLeftLeftLeft : (nearBinaryPrimeIndexRange 72503 2000).length = 175 :=
  (nearBinaryPrimeIndexRange_length_add 72503 1000 1000).trans
    (congrArg₂ Nat.add block00 block01)

private theorem near_binary_prime_window_count_highLeftLeftLeftRight : (nearBinaryPrimeIndexRange 74503 2000).length = 178 :=
  (nearBinaryPrimeIndexRange_length_add 74503 1000 1000).trans
    (congrArg₂ Nat.add block02 block03)

private theorem near_binary_prime_window_count_highLeftLeftLeft : (nearBinaryPrimeIndexRange 72503 4000).length = 353 :=
  (nearBinaryPrimeIndexRange_length_add 72503 2000 2000).trans
    (congrArg₂ Nat.add near_binary_prime_window_count_highLeftLeftLeftLeft near_binary_prime_window_count_highLeftLeftLeftRight)

private theorem near_binary_prime_window_count_highLeftLeftRightLeft : (nearBinaryPrimeIndexRange 76503 2000).length = 177 :=
  (nearBinaryPrimeIndexRange_length_add 76503 1000 1000).trans
    (congrArg₂ Nat.add block04 block05)

private theorem near_binary_prime_window_count_highLeftLeftRightRight : (nearBinaryPrimeIndexRange 78503 2000).length = 177 :=
  (nearBinaryPrimeIndexRange_length_add 78503 1000 1000).trans
    (congrArg₂ Nat.add block06 block07)

private theorem near_binary_prime_window_count_highLeftLeftRight : (nearBinaryPrimeIndexRange 76503 4000).length = 354 :=
  (nearBinaryPrimeIndexRange_length_add 76503 2000 2000).trans
    (congrArg₂ Nat.add near_binary_prime_window_count_highLeftLeftRightLeft near_binary_prime_window_count_highLeftLeftRightRight)

private theorem near_binary_prime_window_count_highLeftLeft : (nearBinaryPrimeIndexRange 72503 8000).length = 707 :=
  (nearBinaryPrimeIndexRange_length_add 72503 4000 4000).trans
    (congrArg₂ Nat.add near_binary_prime_window_count_highLeftLeftLeft near_binary_prime_window_count_highLeftLeftRight)

private theorem near_binary_prime_window_count_highLeftRightLeftLeft : (nearBinaryPrimeIndexRange 80503 2000).length = 186 :=
  (nearBinaryPrimeIndexRange_length_add 80503 1000 1000).trans
    (congrArg₂ Nat.add block08 block09)

private theorem near_binary_prime_window_count_highLeftRightLeftRight : (nearBinaryPrimeIndexRange 82503 2000).length = 172 :=
  (nearBinaryPrimeIndexRange_length_add 82503 1000 1000).trans
    (congrArg₂ Nat.add block10 block11)

private theorem near_binary_prime_window_count_highLeftRightLeft : (nearBinaryPrimeIndexRange 80503 4000).length = 358 :=
  (nearBinaryPrimeIndexRange_length_add 80503 2000 2000).trans
    (congrArg₂ Nat.add near_binary_prime_window_count_highLeftRightLeftLeft near_binary_prime_window_count_highLeftRightLeftRight)

private theorem near_binary_prime_window_count_highLeftRightRightLeft : (nearBinaryPrimeIndexRange 84503 2000).length = 175 :=
  (nearBinaryPrimeIndexRange_length_add 84503 1000 1000).trans
    (congrArg₂ Nat.add block12 block13)

private theorem near_binary_prime_window_count_highLeftRightRightRightRight : (nearBinaryPrimeIndexRange 87503 2000).length = 174 :=
  (nearBinaryPrimeIndexRange_length_add 87503 1000 1000).trans
    (congrArg₂ Nat.add block15 block16)

private theorem near_binary_prime_window_count_highLeftRightRightRight : (nearBinaryPrimeIndexRange 86503 3000).length = 254 :=
  (nearBinaryPrimeIndexRange_length_add 86503 1000 2000).trans
    (congrArg₂ Nat.add block14 near_binary_prime_window_count_highLeftRightRightRightRight)

private theorem near_binary_prime_window_count_highLeftRightRight : (nearBinaryPrimeIndexRange 84503 5000).length = 429 :=
  (nearBinaryPrimeIndexRange_length_add 84503 2000 3000).trans
    (congrArg₂ Nat.add near_binary_prime_window_count_highLeftRightRightLeft near_binary_prime_window_count_highLeftRightRightRight)

private theorem near_binary_prime_window_count_highLeftRight : (nearBinaryPrimeIndexRange 80503 9000).length = 787 :=
  (nearBinaryPrimeIndexRange_length_add 80503 4000 5000).trans
    (congrArg₂ Nat.add near_binary_prime_window_count_highLeftRightLeft near_binary_prime_window_count_highLeftRightRight)

private theorem near_binary_prime_window_count_highLeft : (nearBinaryPrimeIndexRange 72503 17000).length = 1494 :=
  (nearBinaryPrimeIndexRange_length_add 72503 8000 9000).trans
    (congrArg₂ Nat.add near_binary_prime_window_count_highLeftLeft near_binary_prime_window_count_highLeftRight)

private theorem near_binary_prime_window_count_highRightLeftLeftLeft : (nearBinaryPrimeIndexRange 89503 2000).length = 182 :=
  (nearBinaryPrimeIndexRange_length_add 89503 1000 1000).trans
    (congrArg₂ Nat.add block17 block18)

private theorem near_binary_prime_window_count_highRightLeftLeftRight : (nearBinaryPrimeIndexRange 91503 2000).length = 182 :=
  (nearBinaryPrimeIndexRange_length_add 91503 1000 1000).trans
    (congrArg₂ Nat.add block19 block20)

private theorem near_binary_prime_window_count_highRightLeftLeft : (nearBinaryPrimeIndexRange 89503 4000).length = 364 :=
  (nearBinaryPrimeIndexRange_length_add 89503 2000 2000).trans
    (congrArg₂ Nat.add near_binary_prime_window_count_highRightLeftLeftLeft near_binary_prime_window_count_highRightLeftLeftRight)

private theorem near_binary_prime_window_count_highRightLeftRightLeft : (nearBinaryPrimeIndexRange 93503 2000).length = 176 :=
  (nearBinaryPrimeIndexRange_length_add 93503 1000 1000).trans
    (congrArg₂ Nat.add block21 block22)

private theorem near_binary_prime_window_count_highRightLeftRightRightRight : (nearBinaryPrimeIndexRange 96503 2000).length = 164 :=
  (nearBinaryPrimeIndexRange_length_add 96503 1000 1000).trans
    (congrArg₂ Nat.add block24 block25)

private theorem near_binary_prime_window_count_highRightLeftRightRight : (nearBinaryPrimeIndexRange 95503 3000).length = 253 :=
  (nearBinaryPrimeIndexRange_length_add 95503 1000 2000).trans
    (congrArg₂ Nat.add block23 near_binary_prime_window_count_highRightLeftRightRightRight)

private theorem near_binary_prime_window_count_highRightLeftRight : (nearBinaryPrimeIndexRange 93503 5000).length = 429 :=
  (nearBinaryPrimeIndexRange_length_add 93503 2000 3000).trans
    (congrArg₂ Nat.add near_binary_prime_window_count_highRightLeftRightLeft near_binary_prime_window_count_highRightLeftRightRight)

private theorem near_binary_prime_window_count_highRightLeft : (nearBinaryPrimeIndexRange 89503 9000).length = 793 :=
  (nearBinaryPrimeIndexRange_length_add 89503 4000 5000).trans
    (congrArg₂ Nat.add near_binary_prime_window_count_highRightLeftLeft near_binary_prime_window_count_highRightLeftRight)

private theorem near_binary_prime_window_count_highRightRightLeftLeft : (nearBinaryPrimeIndexRange 98503 2000).length = 174 :=
  (nearBinaryPrimeIndexRange_length_add 98503 1000 1000).trans
    (congrArg₂ Nat.add block26 block27)

private theorem near_binary_prime_window_count_highRightRightLeftRight : (nearBinaryPrimeIndexRange 100503 2000).length = 181 :=
  (nearBinaryPrimeIndexRange_length_add 100503 1000 1000).trans
    (congrArg₂ Nat.add block28 block29)

private theorem near_binary_prime_window_count_highRightRightLeft : (nearBinaryPrimeIndexRange 98503 4000).length = 355 :=
  (nearBinaryPrimeIndexRange_length_add 98503 2000 2000).trans
    (congrArg₂ Nat.add near_binary_prime_window_count_highRightRightLeftLeft near_binary_prime_window_count_highRightRightLeftRight)

private theorem near_binary_prime_window_count_highRightRightRightLeft : (nearBinaryPrimeIndexRange 102503 2000).length = 162 :=
  (nearBinaryPrimeIndexRange_length_add 102503 1000 1000).trans
    (congrArg₂ Nat.add block30 block31)

private theorem near_binary_prime_window_count_highRightRightRightRightRight : (nearBinaryPrimeIndexRange 105503 1333).length = 118 :=
  (nearBinaryPrimeIndexRange_length_add 105503 1000 333).trans
    (congrArg₂ Nat.add block33 block34)

private theorem near_binary_prime_window_count_highRightRightRightRight : (nearBinaryPrimeIndexRange 104503 2333).length = 206 :=
  (nearBinaryPrimeIndexRange_length_add 104503 1000 1333).trans
    (congrArg₂ Nat.add block32 near_binary_prime_window_count_highRightRightRightRightRight)

private theorem near_binary_prime_window_count_highRightRightRight : (nearBinaryPrimeIndexRange 102503 4333).length = 368 :=
  (nearBinaryPrimeIndexRange_length_add 102503 2000 2333).trans
    (congrArg₂ Nat.add near_binary_prime_window_count_highRightRightRightLeft near_binary_prime_window_count_highRightRightRightRight)

private theorem near_binary_prime_window_count_highRightRight : (nearBinaryPrimeIndexRange 98503 8333).length = 723 :=
  (nearBinaryPrimeIndexRange_length_add 98503 4000 4333).trans
    (congrArg₂ Nat.add near_binary_prime_window_count_highRightRightLeft near_binary_prime_window_count_highRightRightRight)

private theorem near_binary_prime_window_count_highRight : (nearBinaryPrimeIndexRange 89503 17333).length = 1516 :=
  (nearBinaryPrimeIndexRange_length_add 89503 9000 8333).trans
    (congrArg₂ Nat.add near_binary_prime_window_count_highRightLeft near_binary_prime_window_count_highRightRight)

private theorem count_adjacent_ranges
    {start next leftLength rightLength length leftCount rightCount count : ℕ}
    (hNext : start + leftLength = next) (hLength : leftLength + rightLength = length)
    (hCount : leftCount + rightCount = count)
    (hLeft : (nearBinaryPrimeIndexRange start leftLength).length = leftCount)
    (hRight : (nearBinaryPrimeIndexRange next rightLength).length = rightCount) :
    (nearBinaryPrimeIndexRange start length).length = count := by
  have hPieces := nearBinaryPrimeIndexRange_length_add start leftLength rightLength
  rw [hLength, hNext, hLeft, hRight, hCount] at hPieces
  exact hPieces

theorem near_binary_prime_window_count_high : (nearBinaryPrimeIndexRange 72503 34333).length = 3010 :=
  count_adjacent_ranges
    (start := 72503) (next := 89503) (leftLength := 17000) (rightLength := 17333)
    (length := 34333) (leftCount := 1494) (rightCount := 1516) (count := 3010)
    rfl rfl rfl near_binary_prime_window_count_highLeft near_binary_prime_window_count_highRight

#print axioms near_binary_prime_window_count_high

end OMA.Erdos1052Z11NearBinaryPrimeWindowCounts
