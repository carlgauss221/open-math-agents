import Erdos1052Z11NearBinaryPrimeWindowCheck

namespace OMA.Erdos1052Z11NearBinaryPrimeWindowCounts

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck
  (nearBinaryPrimeIndexRange nearBinaryPrimeIndexRange_length_add)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

private theorem block00 : (nearBinaryPrimeIndexRange 2503 1000).length = 122 := by
  decide +kernel

private theorem block01 : (nearBinaryPrimeIndexRange 3503 1000).length = 121 := by
  decide +kernel

private theorem block02 : (nearBinaryPrimeIndexRange 4503 1000).length = 116 := by
  decide +kernel

private theorem block03 : (nearBinaryPrimeIndexRange 5503 1000).length = 116 := by
  decide +kernel

private theorem block04 : (nearBinaryPrimeIndexRange 6503 1000).length = 108 := by
  decide +kernel

private theorem block05 : (nearBinaryPrimeIndexRange 7503 1000).length = 110 := by
  decide +kernel

private theorem block06 : (nearBinaryPrimeIndexRange 8503 1000).length = 117 := by
  decide +kernel

private theorem block07 : (nearBinaryPrimeIndexRange 9503 1000).length = 108 := by
  decide +kernel

private theorem block08 : (nearBinaryPrimeIndexRange 10503 1000).length = 102 := by
  decide +kernel

private theorem block09 : (nearBinaryPrimeIndexRange 11503 1000).length = 105 := by
  decide +kernel

private theorem block10 : (nearBinaryPrimeIndexRange 12503 1000).length = 108 := by
  decide +kernel

private theorem block11 : (nearBinaryPrimeIndexRange 13503 1000).length = 98 := by
  decide +kernel

private theorem block12 : (nearBinaryPrimeIndexRange 14503 1000).length = 112 := by
  decide +kernel

private theorem block13 : (nearBinaryPrimeIndexRange 15503 1000).length = 102 := by
  decide +kernel

private theorem block14 : (nearBinaryPrimeIndexRange 16503 1000).length = 102 := by
  decide +kernel

private theorem block15 : (nearBinaryPrimeIndexRange 17503 1000).length = 104 := by
  decide +kernel

private theorem block16 : (nearBinaryPrimeIndexRange 18503 1000).length = 95 := by
  decide +kernel

private theorem block17 : (nearBinaryPrimeIndexRange 19503 1000).length = 100 := by
  decide +kernel

private theorem block18 : (nearBinaryPrimeIndexRange 20503 1000).length = 99 := by
  decide +kernel

private theorem block19 : (nearBinaryPrimeIndexRange 21503 1000).length = 104 := by
  decide +kernel

private theorem block20 : (nearBinaryPrimeIndexRange 22503 1000).length = 97 := by
  decide +kernel

private theorem block21 : (nearBinaryPrimeIndexRange 23503 1000).length = 105 := by
  decide +kernel

private theorem block22 : (nearBinaryPrimeIndexRange 24503 1000).length = 92 := by
  decide +kernel

private theorem block23 : (nearBinaryPrimeIndexRange 25503 1000).length = 101 := by
  decide +kernel

private theorem block24 : (nearBinaryPrimeIndexRange 26503 1000).length = 93 := by
  decide +kernel

private theorem block25 : (nearBinaryPrimeIndexRange 27503 1000).length = 96 := by
  decide +kernel

private theorem block26 : (nearBinaryPrimeIndexRange 28503 1000).length = 104 := by
  decide +kernel

private theorem block27 : (nearBinaryPrimeIndexRange 29503 1000).length = 89 := by
  decide +kernel

private theorem block28 : (nearBinaryPrimeIndexRange 30503 1000).length = 96 := by
  decide +kernel

private theorem block29 : (nearBinaryPrimeIndexRange 31503 1000).length = 98 := by
  decide +kernel

private theorem block30 : (nearBinaryPrimeIndexRange 32503 1000).length = 99 := by
  decide +kernel

private theorem block31 : (nearBinaryPrimeIndexRange 33503 1000).length = 100 := by
  decide +kernel

private theorem block32 : (nearBinaryPrimeIndexRange 34503 1000).length = 92 := by
  decide +kernel

private theorem block33 : (nearBinaryPrimeIndexRange 35503 1000).length = 92 := by
  decide +kernel

private theorem block34 : (nearBinaryPrimeIndexRange 36503 1000).length = 99 := by
  decide +kernel

private theorem join_count {start left right next length countLeft countRight count : ℕ}
    (hLeft : (nearBinaryPrimeIndexRange start left).length = countLeft)
    (hRight : (nearBinaryPrimeIndexRange next right).length = countRight)
    (hNext : start + left = next) (hLength : left + right = length)
    (hCount : countLeft + countRight = count) :
    (nearBinaryPrimeIndexRange start length).length = count := by
  subst next
  subst length
  subst count
  exact (nearBinaryPrimeIndexRange_length_add start left right).trans
    (congrArg₂ Nat.add hLeft hRight)

private theorem near_binary_prime_window_count_lowLeftLeftLeftLeft : (nearBinaryPrimeIndexRange 2503 2000).length = 243 :=
  join_count (length := 2000) (count := 243)
    block00 block01 rfl rfl rfl

private theorem near_binary_prime_window_count_lowLeftLeftLeftRight : (nearBinaryPrimeIndexRange 4503 2000).length = 232 :=
  join_count (length := 2000) (count := 232)
    block02 block03 rfl rfl rfl

private theorem near_binary_prime_window_count_lowLeftLeftLeft : (nearBinaryPrimeIndexRange 2503 4000).length = 475 :=
  join_count (length := 4000) (count := 475)
    near_binary_prime_window_count_lowLeftLeftLeftLeft near_binary_prime_window_count_lowLeftLeftLeftRight rfl rfl rfl

private theorem near_binary_prime_window_count_lowLeftLeftRightLeft : (nearBinaryPrimeIndexRange 6503 2000).length = 218 :=
  join_count (length := 2000) (count := 218)
    block04 block05 rfl rfl rfl

private theorem near_binary_prime_window_count_lowLeftLeftRightRight : (nearBinaryPrimeIndexRange 8503 2000).length = 225 :=
  join_count (length := 2000) (count := 225)
    block06 block07 rfl rfl rfl

private theorem near_binary_prime_window_count_lowLeftLeftRight : (nearBinaryPrimeIndexRange 6503 4000).length = 443 :=
  join_count (length := 4000) (count := 443)
    near_binary_prime_window_count_lowLeftLeftRightLeft near_binary_prime_window_count_lowLeftLeftRightRight rfl rfl rfl

private theorem near_binary_prime_window_count_lowLeftLeft : (nearBinaryPrimeIndexRange 2503 8000).length = 918 :=
  join_count (length := 8000) (count := 918)
    near_binary_prime_window_count_lowLeftLeftLeft near_binary_prime_window_count_lowLeftLeftRight rfl rfl rfl

private theorem near_binary_prime_window_count_lowLeftRightLeftLeft : (nearBinaryPrimeIndexRange 10503 2000).length = 207 :=
  join_count (length := 2000) (count := 207)
    block08 block09 rfl rfl rfl

private theorem near_binary_prime_window_count_lowLeftRightLeftRight : (nearBinaryPrimeIndexRange 12503 2000).length = 206 :=
  join_count (length := 2000) (count := 206)
    block10 block11 rfl rfl rfl

private theorem near_binary_prime_window_count_lowLeftRightLeft : (nearBinaryPrimeIndexRange 10503 4000).length = 413 :=
  join_count (length := 4000) (count := 413)
    near_binary_prime_window_count_lowLeftRightLeftLeft near_binary_prime_window_count_lowLeftRightLeftRight rfl rfl rfl

private theorem near_binary_prime_window_count_lowLeftRightRightLeft : (nearBinaryPrimeIndexRange 14503 2000).length = 214 :=
  join_count (length := 2000) (count := 214)
    block12 block13 rfl rfl rfl

private theorem near_binary_prime_window_count_lowLeftRightRightRightRight : (nearBinaryPrimeIndexRange 17503 2000).length = 199 :=
  join_count (length := 2000) (count := 199)
    block15 block16 rfl rfl rfl

private theorem near_binary_prime_window_count_lowLeftRightRightRight : (nearBinaryPrimeIndexRange 16503 3000).length = 301 :=
  join_count (length := 3000) (count := 301)
    block14 near_binary_prime_window_count_lowLeftRightRightRightRight rfl rfl rfl

private theorem near_binary_prime_window_count_lowLeftRightRight : (nearBinaryPrimeIndexRange 14503 5000).length = 515 :=
  join_count (length := 5000) (count := 515)
    near_binary_prime_window_count_lowLeftRightRightLeft near_binary_prime_window_count_lowLeftRightRightRight rfl rfl rfl

private theorem near_binary_prime_window_count_lowLeftRight : (nearBinaryPrimeIndexRange 10503 9000).length = 928 :=
  join_count (length := 9000) (count := 928)
    near_binary_prime_window_count_lowLeftRightLeft near_binary_prime_window_count_lowLeftRightRight rfl rfl rfl

private theorem near_binary_prime_window_count_lowLeft : (nearBinaryPrimeIndexRange 2503 17000).length = 1846 :=
  join_count (length := 17000) (count := 1846)
    near_binary_prime_window_count_lowLeftLeft near_binary_prime_window_count_lowLeftRight rfl rfl rfl

private theorem near_binary_prime_window_count_lowRightLeftLeftLeft : (nearBinaryPrimeIndexRange 19503 2000).length = 199 :=
  join_count (length := 2000) (count := 199)
    block17 block18 rfl rfl rfl

private theorem near_binary_prime_window_count_lowRightLeftLeftRight : (nearBinaryPrimeIndexRange 21503 2000).length = 201 :=
  join_count (length := 2000) (count := 201)
    block19 block20 rfl rfl rfl

private theorem near_binary_prime_window_count_lowRightLeftLeft : (nearBinaryPrimeIndexRange 19503 4000).length = 400 :=
  join_count (length := 4000) (count := 400)
    near_binary_prime_window_count_lowRightLeftLeftLeft near_binary_prime_window_count_lowRightLeftLeftRight rfl rfl rfl

private theorem near_binary_prime_window_count_lowRightLeftRightLeft : (nearBinaryPrimeIndexRange 23503 2000).length = 197 :=
  join_count (length := 2000) (count := 197)
    block21 block22 rfl rfl rfl

private theorem near_binary_prime_window_count_lowRightLeftRightRightRight : (nearBinaryPrimeIndexRange 26503 2000).length = 189 :=
  join_count (length := 2000) (count := 189)
    block24 block25 rfl rfl rfl

private theorem near_binary_prime_window_count_lowRightLeftRightRight : (nearBinaryPrimeIndexRange 25503 3000).length = 290 :=
  join_count (length := 3000) (count := 290)
    block23 near_binary_prime_window_count_lowRightLeftRightRightRight rfl rfl rfl

private theorem near_binary_prime_window_count_lowRightLeftRight : (nearBinaryPrimeIndexRange 23503 5000).length = 487 :=
  join_count (length := 5000) (count := 487)
    near_binary_prime_window_count_lowRightLeftRightLeft near_binary_prime_window_count_lowRightLeftRightRight rfl rfl rfl

private theorem near_binary_prime_window_count_lowRightLeft : (nearBinaryPrimeIndexRange 19503 9000).length = 887 :=
  join_count (length := 9000) (count := 887)
    near_binary_prime_window_count_lowRightLeftLeft near_binary_prime_window_count_lowRightLeftRight rfl rfl rfl

private theorem near_binary_prime_window_count_lowRightRightLeftLeft : (nearBinaryPrimeIndexRange 28503 2000).length = 193 :=
  join_count (length := 2000) (count := 193)
    block26 block27 rfl rfl rfl

private theorem near_binary_prime_window_count_lowRightRightLeftRight : (nearBinaryPrimeIndexRange 30503 2000).length = 194 :=
  join_count (length := 2000) (count := 194)
    block28 block29 rfl rfl rfl

private theorem near_binary_prime_window_count_lowRightRightLeft : (nearBinaryPrimeIndexRange 28503 4000).length = 387 :=
  join_count (length := 4000) (count := 387)
    near_binary_prime_window_count_lowRightRightLeftLeft near_binary_prime_window_count_lowRightRightLeftRight rfl rfl rfl

private theorem near_binary_prime_window_count_lowRightRightRightLeft : (nearBinaryPrimeIndexRange 32503 2000).length = 199 :=
  join_count (length := 2000) (count := 199)
    block30 block31 rfl rfl rfl

private theorem near_binary_prime_window_count_lowRightRightRightRightRight : (nearBinaryPrimeIndexRange 35503 2000).length = 191 :=
  join_count (length := 2000) (count := 191)
    block33 block34 rfl rfl rfl

private theorem near_binary_prime_window_count_lowRightRightRightRight : (nearBinaryPrimeIndexRange 34503 3000).length = 283 :=
  join_count (length := 3000) (count := 283)
    block32 near_binary_prime_window_count_lowRightRightRightRightRight rfl rfl rfl

private theorem near_binary_prime_window_count_lowRightRightRight : (nearBinaryPrimeIndexRange 32503 5000).length = 482 :=
  join_count (length := 5000) (count := 482)
    near_binary_prime_window_count_lowRightRightRightLeft near_binary_prime_window_count_lowRightRightRightRight rfl rfl rfl

private theorem near_binary_prime_window_count_lowRightRight : (nearBinaryPrimeIndexRange 28503 9000).length = 869 :=
  join_count (length := 9000) (count := 869)
    near_binary_prime_window_count_lowRightRightLeft near_binary_prime_window_count_lowRightRightRight rfl rfl rfl

private theorem near_binary_prime_window_count_lowRight : (nearBinaryPrimeIndexRange 19503 18000).length = 1756 :=
  join_count (length := 18000) (count := 1756)
    near_binary_prime_window_count_lowRightLeft near_binary_prime_window_count_lowRightRight rfl rfl rfl

theorem near_binary_prime_window_count_low : (nearBinaryPrimeIndexRange 2503 35000).length = 3602 :=
  join_count (length := 35000) (count := 3602)
    near_binary_prime_window_count_lowLeft near_binary_prime_window_count_lowRight rfl rfl rfl

#print axioms near_binary_prime_window_count_low

end OMA.Erdos1052Z11NearBinaryPrimeWindowCounts
