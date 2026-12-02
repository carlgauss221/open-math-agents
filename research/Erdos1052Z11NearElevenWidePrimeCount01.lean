import Erdos1052Z11NearElevenWidePrimeCountJoin

namespace OMA.Erdos1052Z11NearElevenWidePrimeCounts

open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck (nearElevenWidePrimeRange)

set_option Elab.async false
set_option maxRecDepth 17000
set_option maxHeartbeats 15000000

private theorem block00 : (nearElevenWidePrimeRange 27491 1000).length = 94 := by
  decide +kernel

private theorem block01 : (nearElevenWidePrimeRange 28491 1000).length = 105 := by
  decide +kernel

private theorem block02 : (nearElevenWidePrimeRange 29491 1000).length = 87 := by
  decide +kernel

private theorem block03 : (nearElevenWidePrimeRange 30491 1000).length = 99 := by
  decide +kernel

private theorem block04 : (nearElevenWidePrimeRange 31491 1000).length = 96 := by
  decide +kernel

private theorem block05 : (nearElevenWidePrimeRange 32491 1000).length = 100 := by
  decide +kernel

private theorem block06 : (nearElevenWidePrimeRange 33491 1000).length = 99 := by
  decide +kernel

private theorem block07 : (nearElevenWidePrimeRange 34491 1000).length = 93 := by
  decide +kernel

private theorem block08 : (nearElevenWidePrimeRange 35491 1000).length = 91 := by
  decide +kernel

private theorem block09 : (nearElevenWidePrimeRange 36491 1000).length = 99 := by
  decide +kernel

private theorem block10 : (nearElevenWidePrimeRange 37491 1000).length = 91 := by
  decide +kernel

private theorem block11 : (nearElevenWidePrimeRange 38491 1000).length = 96 := by
  decide +kernel

private theorem block12 : (nearElevenWidePrimeRange 39491 1000).length = 90 := by
  decide +kernel

private theorem block13 : (nearElevenWidePrimeRange 40491 1000).length = 94 := by
  decide +kernel

private theorem block14 : (nearElevenWidePrimeRange 41491 1000).length = 107 := by
  decide +kernel

private theorem block15 : (nearElevenWidePrimeRange 42491 1000).length = 88 := by
  decide +kernel

private theorem block16 : (nearElevenWidePrimeRange 43491 1000).length = 89 := by
  decide +kernel

private theorem block17 : (nearElevenWidePrimeRange 44491 1000).length = 93 := by
  decide +kernel

private theorem block18 : (nearElevenWidePrimeRange 45491 1000).length = 90 := by
  decide +kernel

private theorem block19 : (nearElevenWidePrimeRange 46491 1000).length = 88 := by
  decide +kernel

private theorem block20 : (nearElevenWidePrimeRange 47491 1000).length = 95 := by
  decide +kernel

private theorem block21 : (nearElevenWidePrimeRange 48491 1000).length = 97 := by
  decide +kernel

private theorem block22 : (nearElevenWidePrimeRange 49491 1000).length = 93 := by
  decide +kernel

private theorem block23 : (nearElevenWidePrimeRange 50491 1000).length = 92 := by
  decide +kernel

private theorem block24 : (nearElevenWidePrimeRange 51491 1000).length = 89 := by
  decide +kernel

private theorem block25 : (nearElevenWidePrimeRange 52491 1000).length = 93 := by
  decide +kernel

private theorem block26 : (nearElevenWidePrimeRange 53491 1000).length = 90 := by
  decide +kernel

private theorem block27 : (nearElevenWidePrimeRange 54491 300).length = 32 := by
  decide +kernel

private theorem eleven_wide_prime_count_01LeftLeftLeftRight : (nearElevenWidePrimeRange 28491 2000).length = 192 :=
  wide_prime_count_join (start := 28491) (left := 1000) (right := 1000)
    (middle := 29491) (length := 2000) (countL := 105) (countR := 87)
    (count := 192) rfl rfl rfl block01 block02

private theorem eleven_wide_prime_count_01LeftLeftLeft : (nearElevenWidePrimeRange 27491 3000).length = 286 :=
  wide_prime_count_join (start := 27491) (left := 1000) (right := 2000)
    (middle := 28491) (length := 3000) (countL := 94) (countR := 192)
    (count := 286) rfl rfl rfl block00 eleven_wide_prime_count_01LeftLeftLeftRight

private theorem eleven_wide_prime_count_01LeftLeftRightLeft : (nearElevenWidePrimeRange 30491 2000).length = 195 :=
  wide_prime_count_join (start := 30491) (left := 1000) (right := 1000)
    (middle := 31491) (length := 2000) (countL := 99) (countR := 96)
    (count := 195) rfl rfl rfl block03 block04

private theorem eleven_wide_prime_count_01LeftLeftRightRight : (nearElevenWidePrimeRange 32491 2000).length = 199 :=
  wide_prime_count_join (start := 32491) (left := 1000) (right := 1000)
    (middle := 33491) (length := 2000) (countL := 100) (countR := 99)
    (count := 199) rfl rfl rfl block05 block06

private theorem eleven_wide_prime_count_01LeftLeftRight : (nearElevenWidePrimeRange 30491 4000).length = 394 :=
  wide_prime_count_join (start := 30491) (left := 2000) (right := 2000)
    (middle := 32491) (length := 4000) (countL := 195) (countR := 199)
    (count := 394) rfl rfl rfl eleven_wide_prime_count_01LeftLeftRightLeft eleven_wide_prime_count_01LeftLeftRightRight

private theorem eleven_wide_prime_count_01LeftLeft : (nearElevenWidePrimeRange 27491 7000).length = 680 :=
  wide_prime_count_join (start := 27491) (left := 3000) (right := 4000)
    (middle := 30491) (length := 7000) (countL := 286) (countR := 394)
    (count := 680) rfl rfl rfl eleven_wide_prime_count_01LeftLeftLeft eleven_wide_prime_count_01LeftLeftRight

private theorem eleven_wide_prime_count_01LeftRightLeftRight : (nearElevenWidePrimeRange 35491 2000).length = 190 :=
  wide_prime_count_join (start := 35491) (left := 1000) (right := 1000)
    (middle := 36491) (length := 2000) (countL := 91) (countR := 99)
    (count := 190) rfl rfl rfl block08 block09

private theorem eleven_wide_prime_count_01LeftRightLeft : (nearElevenWidePrimeRange 34491 3000).length = 283 :=
  wide_prime_count_join (start := 34491) (left := 1000) (right := 2000)
    (middle := 35491) (length := 3000) (countL := 93) (countR := 190)
    (count := 283) rfl rfl rfl block07 eleven_wide_prime_count_01LeftRightLeftRight

private theorem eleven_wide_prime_count_01LeftRightRightLeft : (nearElevenWidePrimeRange 37491 2000).length = 187 :=
  wide_prime_count_join (start := 37491) (left := 1000) (right := 1000)
    (middle := 38491) (length := 2000) (countL := 91) (countR := 96)
    (count := 187) rfl rfl rfl block10 block11

private theorem eleven_wide_prime_count_01LeftRightRightRight : (nearElevenWidePrimeRange 39491 2000).length = 184 :=
  wide_prime_count_join (start := 39491) (left := 1000) (right := 1000)
    (middle := 40491) (length := 2000) (countL := 90) (countR := 94)
    (count := 184) rfl rfl rfl block12 block13

private theorem eleven_wide_prime_count_01LeftRightRight : (nearElevenWidePrimeRange 37491 4000).length = 371 :=
  wide_prime_count_join (start := 37491) (left := 2000) (right := 2000)
    (middle := 39491) (length := 4000) (countL := 187) (countR := 184)
    (count := 371) rfl rfl rfl eleven_wide_prime_count_01LeftRightRightLeft eleven_wide_prime_count_01LeftRightRightRight

private theorem eleven_wide_prime_count_01LeftRight : (nearElevenWidePrimeRange 34491 7000).length = 654 :=
  wide_prime_count_join (start := 34491) (left := 3000) (right := 4000)
    (middle := 37491) (length := 7000) (countL := 283) (countR := 371)
    (count := 654) rfl rfl rfl eleven_wide_prime_count_01LeftRightLeft eleven_wide_prime_count_01LeftRightRight

private theorem eleven_wide_prime_count_01Left : (nearElevenWidePrimeRange 27491 14000).length = 1334 :=
  wide_prime_count_join (start := 27491) (left := 7000) (right := 7000)
    (middle := 34491) (length := 14000) (countL := 680) (countR := 654)
    (count := 1334) rfl rfl rfl eleven_wide_prime_count_01LeftLeft eleven_wide_prime_count_01LeftRight

private theorem eleven_wide_prime_count_01RightLeftLeftRight : (nearElevenWidePrimeRange 42491 2000).length = 177 :=
  wide_prime_count_join (start := 42491) (left := 1000) (right := 1000)
    (middle := 43491) (length := 2000) (countL := 88) (countR := 89)
    (count := 177) rfl rfl rfl block15 block16

private theorem eleven_wide_prime_count_01RightLeftLeft : (nearElevenWidePrimeRange 41491 3000).length = 284 :=
  wide_prime_count_join (start := 41491) (left := 1000) (right := 2000)
    (middle := 42491) (length := 3000) (countL := 107) (countR := 177)
    (count := 284) rfl rfl rfl block14 eleven_wide_prime_count_01RightLeftLeftRight

private theorem eleven_wide_prime_count_01RightLeftRightLeft : (nearElevenWidePrimeRange 44491 2000).length = 183 :=
  wide_prime_count_join (start := 44491) (left := 1000) (right := 1000)
    (middle := 45491) (length := 2000) (countL := 93) (countR := 90)
    (count := 183) rfl rfl rfl block17 block18

private theorem eleven_wide_prime_count_01RightLeftRightRight : (nearElevenWidePrimeRange 46491 2000).length = 183 :=
  wide_prime_count_join (start := 46491) (left := 1000) (right := 1000)
    (middle := 47491) (length := 2000) (countL := 88) (countR := 95)
    (count := 183) rfl rfl rfl block19 block20

private theorem eleven_wide_prime_count_01RightLeftRight : (nearElevenWidePrimeRange 44491 4000).length = 366 :=
  wide_prime_count_join (start := 44491) (left := 2000) (right := 2000)
    (middle := 46491) (length := 4000) (countL := 183) (countR := 183)
    (count := 366) rfl rfl rfl eleven_wide_prime_count_01RightLeftRightLeft eleven_wide_prime_count_01RightLeftRightRight

private theorem eleven_wide_prime_count_01RightLeft : (nearElevenWidePrimeRange 41491 7000).length = 650 :=
  wide_prime_count_join (start := 41491) (left := 3000) (right := 4000)
    (middle := 44491) (length := 7000) (countL := 284) (countR := 366)
    (count := 650) rfl rfl rfl eleven_wide_prime_count_01RightLeftLeft eleven_wide_prime_count_01RightLeftRight

private theorem eleven_wide_prime_count_01RightRightLeftRight : (nearElevenWidePrimeRange 49491 2000).length = 185 :=
  wide_prime_count_join (start := 49491) (left := 1000) (right := 1000)
    (middle := 50491) (length := 2000) (countL := 93) (countR := 92)
    (count := 185) rfl rfl rfl block22 block23

private theorem eleven_wide_prime_count_01RightRightLeft : (nearElevenWidePrimeRange 48491 3000).length = 282 :=
  wide_prime_count_join (start := 48491) (left := 1000) (right := 2000)
    (middle := 49491) (length := 3000) (countL := 97) (countR := 185)
    (count := 282) rfl rfl rfl block21 eleven_wide_prime_count_01RightRightLeftRight

private theorem eleven_wide_prime_count_01RightRightRightLeft : (nearElevenWidePrimeRange 51491 2000).length = 182 :=
  wide_prime_count_join (start := 51491) (left := 1000) (right := 1000)
    (middle := 52491) (length := 2000) (countL := 89) (countR := 93)
    (count := 182) rfl rfl rfl block24 block25

private theorem eleven_wide_prime_count_01RightRightRightRight : (nearElevenWidePrimeRange 53491 1300).length = 122 :=
  wide_prime_count_join (start := 53491) (left := 1000) (right := 300)
    (middle := 54491) (length := 1300) (countL := 90) (countR := 32)
    (count := 122) rfl rfl rfl block26 block27

private theorem eleven_wide_prime_count_01RightRightRight : (nearElevenWidePrimeRange 51491 3300).length = 304 :=
  wide_prime_count_join (start := 51491) (left := 2000) (right := 1300)
    (middle := 53491) (length := 3300) (countL := 182) (countR := 122)
    (count := 304) rfl rfl rfl eleven_wide_prime_count_01RightRightRightLeft eleven_wide_prime_count_01RightRightRightRight

private theorem eleven_wide_prime_count_01RightRight : (nearElevenWidePrimeRange 48491 6300).length = 586 :=
  wide_prime_count_join (start := 48491) (left := 3000) (right := 3300)
    (middle := 51491) (length := 6300) (countL := 282) (countR := 304)
    (count := 586) rfl rfl rfl eleven_wide_prime_count_01RightRightLeft eleven_wide_prime_count_01RightRightRight

private theorem eleven_wide_prime_count_01Right : (nearElevenWidePrimeRange 41491 13300).length = 1236 :=
  wide_prime_count_join (start := 41491) (left := 7000) (right := 6300)
    (middle := 48491) (length := 13300) (countL := 650) (countR := 586)
    (count := 1236) rfl rfl rfl eleven_wide_prime_count_01RightLeft eleven_wide_prime_count_01RightRight

theorem eleven_wide_prime_count_01 : (nearElevenWidePrimeRange 27491 27300).length = 2570 :=
  wide_prime_count_join (start := 27491) (left := 14000) (right := 13300)
    (middle := 41491) (length := 27300) (countL := 1334) (countR := 1236)
    (count := 2570) rfl rfl rfl eleven_wide_prime_count_01Left eleven_wide_prime_count_01Right

#print axioms eleven_wide_prime_count_01

end OMA.Erdos1052Z11NearElevenWidePrimeCounts
