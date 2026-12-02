import Erdos1052Z11NearBinaryPrimeWindowCheck

namespace OMA.Erdos1052Z11NearBinaryPrimeWindowCounts

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck
  (nearBinaryPrimeIndexRange nearBinaryPrimeIndexRange_length_add)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

private theorem block00 : (nearBinaryPrimeIndexRange 37503 1000).length = 90 := by
  decide +kernel

private theorem block01 : (nearBinaryPrimeIndexRange 38503 1000).length = 96 := by
  decide +kernel

private theorem block02 : (nearBinaryPrimeIndexRange 39503 1000).length = 91 := by
  decide +kernel

private theorem block03 : (nearBinaryPrimeIndexRange 40503 1000).length = 93 := by
  decide +kernel

private theorem block04 : (nearBinaryPrimeIndexRange 41503 1000).length = 108 := by
  decide +kernel

private theorem block05 : (nearBinaryPrimeIndexRange 42503 1000).length = 87 := by
  decide +kernel

private theorem block06 : (nearBinaryPrimeIndexRange 43503 1000).length = 91 := by
  decide +kernel

private theorem block07 : (nearBinaryPrimeIndexRange 44503 1000).length = 92 := by
  decide +kernel

private theorem block08 : (nearBinaryPrimeIndexRange 45503 1000).length = 89 := by
  decide +kernel

private theorem block09 : (nearBinaryPrimeIndexRange 46503 1000).length = 90 := by
  decide +kernel

private theorem block10 : (nearBinaryPrimeIndexRange 47503 1000).length = 94 := by
  decide +kernel

private theorem block11 : (nearBinaryPrimeIndexRange 48503 1000).length = 96 := by
  decide +kernel

private theorem block12 : (nearBinaryPrimeIndexRange 49503 1000).length = 93 := by
  decide +kernel

private theorem block13 : (nearBinaryPrimeIndexRange 50503 1000).length = 91 := by
  decide +kernel

private theorem block14 : (nearBinaryPrimeIndexRange 51503 1000).length = 90 := by
  decide +kernel

private theorem block15 : (nearBinaryPrimeIndexRange 52503 1000).length = 92 := by
  decide +kernel

private theorem block16 : (nearBinaryPrimeIndexRange 53503 1000).length = 93 := by
  decide +kernel

private theorem block17 : (nearBinaryPrimeIndexRange 54503 1000).length = 88 := by
  decide +kernel

private theorem block18 : (nearBinaryPrimeIndexRange 55503 1000).length = 96 := by
  decide +kernel

private theorem block19 : (nearBinaryPrimeIndexRange 56503 1000).length = 98 := by
  decide +kernel

private theorem block20 : (nearBinaryPrimeIndexRange 57503 1000).length = 95 := by
  decide +kernel

private theorem block21 : (nearBinaryPrimeIndexRange 58503 1000).length = 94 := by
  decide +kernel

private theorem block22 : (nearBinaryPrimeIndexRange 59503 1000).length = 84 := by
  decide +kernel

private theorem block23 : (nearBinaryPrimeIndexRange 60503 1000).length = 86 := by
  decide +kernel

private theorem block24 : (nearBinaryPrimeIndexRange 61503 1000).length = 90 := by
  decide +kernel

private theorem block25 : (nearBinaryPrimeIndexRange 62503 1000).length = 89 := by
  decide +kernel

private theorem block26 : (nearBinaryPrimeIndexRange 63503 1000).length = 88 := by
  decide +kernel

private theorem block27 : (nearBinaryPrimeIndexRange 64503 1000).length = 87 := by
  decide +kernel

private theorem block28 : (nearBinaryPrimeIndexRange 65503 1000).length = 90 := by
  decide +kernel

private theorem block29 : (nearBinaryPrimeIndexRange 66503 1000).length = 95 := by
  decide +kernel

private theorem block30 : (nearBinaryPrimeIndexRange 67503 1000).length = 87 := by
  decide +kernel

private theorem block31 : (nearBinaryPrimeIndexRange 68503 1000).length = 90 := by
  decide +kernel

private theorem block32 : (nearBinaryPrimeIndexRange 69503 1000).length = 84 := by
  decide +kernel

private theorem block33 : (nearBinaryPrimeIndexRange 70503 1000).length = 96 := by
  decide +kernel

private theorem block34 : (nearBinaryPrimeIndexRange 71503 1000).length = 90 := by
  decide +kernel

private theorem middle_count_join (start left right next size countLeft countRight count : ℕ)
    (hNext : start + left = next) (hSize : left + right = size)
    (hCount : countLeft + countRight = count)
    (hLeft : (nearBinaryPrimeIndexRange start left).length = countLeft)
    (hRight : (nearBinaryPrimeIndexRange next right).length = countRight) :
    (nearBinaryPrimeIndexRange start size).length = count := by
  subst next
  subst size
  subst count
  exact (nearBinaryPrimeIndexRange_length_add start left right).trans (congrArg₂ Nat.add hLeft hRight)

private theorem near_binary_prime_window_count_middleLeftLeftLeftLeft : (nearBinaryPrimeIndexRange 37503 2000).length = 186 :=
  middle_count_join 37503 1000 1000 38503 2000 90 96 186 rfl rfl rfl
    block00 block01

private theorem near_binary_prime_window_count_middleLeftLeftLeftRight : (nearBinaryPrimeIndexRange 39503 2000).length = 184 :=
  middle_count_join 39503 1000 1000 40503 2000 91 93 184 rfl rfl rfl
    block02 block03

private theorem near_binary_prime_window_count_middleLeftLeftLeft : (nearBinaryPrimeIndexRange 37503 4000).length = 370 :=
  middle_count_join 37503 2000 2000 39503 4000 186 184 370 rfl rfl rfl
    near_binary_prime_window_count_middleLeftLeftLeftLeft near_binary_prime_window_count_middleLeftLeftLeftRight

private theorem near_binary_prime_window_count_middleLeftLeftRightLeft : (nearBinaryPrimeIndexRange 41503 2000).length = 195 :=
  middle_count_join 41503 1000 1000 42503 2000 108 87 195 rfl rfl rfl
    block04 block05

private theorem near_binary_prime_window_count_middleLeftLeftRightRight : (nearBinaryPrimeIndexRange 43503 2000).length = 183 :=
  middle_count_join 43503 1000 1000 44503 2000 91 92 183 rfl rfl rfl
    block06 block07

private theorem near_binary_prime_window_count_middleLeftLeftRight : (nearBinaryPrimeIndexRange 41503 4000).length = 378 :=
  middle_count_join 41503 2000 2000 43503 4000 195 183 378 rfl rfl rfl
    near_binary_prime_window_count_middleLeftLeftRightLeft near_binary_prime_window_count_middleLeftLeftRightRight

private theorem near_binary_prime_window_count_middleLeftLeft : (nearBinaryPrimeIndexRange 37503 8000).length = 748 :=
  middle_count_join 37503 4000 4000 41503 8000 370 378 748 rfl rfl rfl
    near_binary_prime_window_count_middleLeftLeftLeft near_binary_prime_window_count_middleLeftLeftRight

private theorem near_binary_prime_window_count_middleLeftRightLeftLeft : (nearBinaryPrimeIndexRange 45503 2000).length = 179 :=
  middle_count_join 45503 1000 1000 46503 2000 89 90 179 rfl rfl rfl
    block08 block09

private theorem near_binary_prime_window_count_middleLeftRightLeftRight : (nearBinaryPrimeIndexRange 47503 2000).length = 190 :=
  middle_count_join 47503 1000 1000 48503 2000 94 96 190 rfl rfl rfl
    block10 block11

private theorem near_binary_prime_window_count_middleLeftRightLeft : (nearBinaryPrimeIndexRange 45503 4000).length = 369 :=
  middle_count_join 45503 2000 2000 47503 4000 179 190 369 rfl rfl rfl
    near_binary_prime_window_count_middleLeftRightLeftLeft near_binary_prime_window_count_middleLeftRightLeftRight

private theorem near_binary_prime_window_count_middleLeftRightRightLeft : (nearBinaryPrimeIndexRange 49503 2000).length = 184 :=
  middle_count_join 49503 1000 1000 50503 2000 93 91 184 rfl rfl rfl
    block12 block13

private theorem near_binary_prime_window_count_middleLeftRightRightRightRight : (nearBinaryPrimeIndexRange 52503 2000).length = 185 :=
  middle_count_join 52503 1000 1000 53503 2000 92 93 185 rfl rfl rfl
    block15 block16

private theorem near_binary_prime_window_count_middleLeftRightRightRight : (nearBinaryPrimeIndexRange 51503 3000).length = 275 :=
  middle_count_join 51503 1000 2000 52503 3000 90 185 275 rfl rfl rfl
    block14 near_binary_prime_window_count_middleLeftRightRightRightRight

private theorem near_binary_prime_window_count_middleLeftRightRight : (nearBinaryPrimeIndexRange 49503 5000).length = 459 :=
  middle_count_join 49503 2000 3000 51503 5000 184 275 459 rfl rfl rfl
    near_binary_prime_window_count_middleLeftRightRightLeft near_binary_prime_window_count_middleLeftRightRightRight

private theorem near_binary_prime_window_count_middleLeftRight : (nearBinaryPrimeIndexRange 45503 9000).length = 828 :=
  middle_count_join 45503 4000 5000 49503 9000 369 459 828 rfl rfl rfl
    near_binary_prime_window_count_middleLeftRightLeft near_binary_prime_window_count_middleLeftRightRight

private theorem near_binary_prime_window_count_middleLeft : (nearBinaryPrimeIndexRange 37503 17000).length = 1576 :=
  middle_count_join 37503 8000 9000 45503 17000 748 828 1576 rfl rfl rfl
    near_binary_prime_window_count_middleLeftLeft near_binary_prime_window_count_middleLeftRight

private theorem near_binary_prime_window_count_middleRightLeftLeftLeft : (nearBinaryPrimeIndexRange 54503 2000).length = 184 :=
  middle_count_join 54503 1000 1000 55503 2000 88 96 184 rfl rfl rfl
    block17 block18

private theorem near_binary_prime_window_count_middleRightLeftLeftRight : (nearBinaryPrimeIndexRange 56503 2000).length = 193 :=
  middle_count_join 56503 1000 1000 57503 2000 98 95 193 rfl rfl rfl
    block19 block20

private theorem near_binary_prime_window_count_middleRightLeftLeft : (nearBinaryPrimeIndexRange 54503 4000).length = 377 :=
  middle_count_join 54503 2000 2000 56503 4000 184 193 377 rfl rfl rfl
    near_binary_prime_window_count_middleRightLeftLeftLeft near_binary_prime_window_count_middleRightLeftLeftRight

private theorem near_binary_prime_window_count_middleRightLeftRightLeft : (nearBinaryPrimeIndexRange 58503 2000).length = 178 :=
  middle_count_join 58503 1000 1000 59503 2000 94 84 178 rfl rfl rfl
    block21 block22

private theorem near_binary_prime_window_count_middleRightLeftRightRightRight : (nearBinaryPrimeIndexRange 61503 2000).length = 179 :=
  middle_count_join 61503 1000 1000 62503 2000 90 89 179 rfl rfl rfl
    block24 block25

private theorem near_binary_prime_window_count_middleRightLeftRightRight : (nearBinaryPrimeIndexRange 60503 3000).length = 265 :=
  middle_count_join 60503 1000 2000 61503 3000 86 179 265 rfl rfl rfl
    block23 near_binary_prime_window_count_middleRightLeftRightRightRight

private theorem near_binary_prime_window_count_middleRightLeftRight : (nearBinaryPrimeIndexRange 58503 5000).length = 443 :=
  middle_count_join 58503 2000 3000 60503 5000 178 265 443 rfl rfl rfl
    near_binary_prime_window_count_middleRightLeftRightLeft near_binary_prime_window_count_middleRightLeftRightRight

private theorem near_binary_prime_window_count_middleRightLeft : (nearBinaryPrimeIndexRange 54503 9000).length = 820 :=
  middle_count_join 54503 4000 5000 58503 9000 377 443 820 rfl rfl rfl
    near_binary_prime_window_count_middleRightLeftLeft near_binary_prime_window_count_middleRightLeftRight

private theorem near_binary_prime_window_count_middleRightRightLeftLeft : (nearBinaryPrimeIndexRange 63503 2000).length = 175 :=
  middle_count_join 63503 1000 1000 64503 2000 88 87 175 rfl rfl rfl
    block26 block27

private theorem near_binary_prime_window_count_middleRightRightLeftRight : (nearBinaryPrimeIndexRange 65503 2000).length = 185 :=
  middle_count_join 65503 1000 1000 66503 2000 90 95 185 rfl rfl rfl
    block28 block29

private theorem near_binary_prime_window_count_middleRightRightLeft : (nearBinaryPrimeIndexRange 63503 4000).length = 360 :=
  middle_count_join 63503 2000 2000 65503 4000 175 185 360 rfl rfl rfl
    near_binary_prime_window_count_middleRightRightLeftLeft near_binary_prime_window_count_middleRightRightLeftRight

private theorem near_binary_prime_window_count_middleRightRightRightLeft : (nearBinaryPrimeIndexRange 67503 2000).length = 177 :=
  middle_count_join 67503 1000 1000 68503 2000 87 90 177 rfl rfl rfl
    block30 block31

private theorem near_binary_prime_window_count_middleRightRightRightRightRight : (nearBinaryPrimeIndexRange 70503 2000).length = 186 :=
  middle_count_join 70503 1000 1000 71503 2000 96 90 186 rfl rfl rfl
    block33 block34

private theorem near_binary_prime_window_count_middleRightRightRightRight : (nearBinaryPrimeIndexRange 69503 3000).length = 270 :=
  middle_count_join 69503 1000 2000 70503 3000 84 186 270 rfl rfl rfl
    block32 near_binary_prime_window_count_middleRightRightRightRightRight

private theorem near_binary_prime_window_count_middleRightRightRight : (nearBinaryPrimeIndexRange 67503 5000).length = 447 :=
  middle_count_join 67503 2000 3000 69503 5000 177 270 447 rfl rfl rfl
    near_binary_prime_window_count_middleRightRightRightLeft near_binary_prime_window_count_middleRightRightRightRight

private theorem near_binary_prime_window_count_middleRightRight : (nearBinaryPrimeIndexRange 63503 9000).length = 807 :=
  middle_count_join 63503 4000 5000 67503 9000 360 447 807 rfl rfl rfl
    near_binary_prime_window_count_middleRightRightLeft near_binary_prime_window_count_middleRightRightRight

private theorem near_binary_prime_window_count_middleRight : (nearBinaryPrimeIndexRange 54503 18000).length = 1627 :=
  middle_count_join 54503 9000 9000 63503 18000 820 807 1627 rfl rfl rfl
    near_binary_prime_window_count_middleRightLeft near_binary_prime_window_count_middleRightRight

theorem near_binary_prime_window_count_middle : (nearBinaryPrimeIndexRange 37503 35000).length = 3203 :=
  middle_count_join 37503 17000 18000 54503 35000 1576 1627 3203 rfl rfl rfl
    near_binary_prime_window_count_middleLeft near_binary_prime_window_count_middleRight

#print axioms near_binary_prime_window_count_middle

end OMA.Erdos1052Z11NearBinaryPrimeWindowCounts
