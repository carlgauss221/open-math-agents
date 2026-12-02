import Erdos1052Z11NearElevenWidePrimeCountJoin

namespace OMA.Erdos1052Z11NearElevenWidePrimeCounts

open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck (nearElevenWidePrimeRange)

set_option Elab.async false
set_option maxRecDepth 17000
set_option maxHeartbeats 15000000

private theorem block00 : (nearElevenWidePrimeRange 82091 1000).length = 87 := by
  decide +kernel

private theorem block01 : (nearElevenWidePrimeRange 83091 1000).length = 83 := by
  decide +kernel

private theorem block02 : (nearElevenWidePrimeRange 84091 1000).length = 87 := by
  decide +kernel

private theorem block03 : (nearElevenWidePrimeRange 85091 1000).length = 84 := by
  decide +kernel

private theorem block04 : (nearElevenWidePrimeRange 86091 1000).length = 88 := by
  decide +kernel

private theorem block05 : (nearElevenWidePrimeRange 87091 1000).length = 93 := by
  decide +kernel

private theorem block06 : (nearElevenWidePrimeRange 88091 1000).length = 80 := by
  decide +kernel

private theorem block07 : (nearElevenWidePrimeRange 89091 1000).length = 96 := by
  decide +kernel

private theorem block08 : (nearElevenWidePrimeRange 90091 1000).length = 81 := by
  decide +kernel

private theorem block09 : (nearElevenWidePrimeRange 91091 1000).length = 87 := by
  decide +kernel

private theorem block10 : (nearElevenWidePrimeRange 92091 1000).length = 97 := by
  decide +kernel

private theorem block11 : (nearElevenWidePrimeRange 93091 1000).length = 86 := by
  decide +kernel

private theorem block12 : (nearElevenWidePrimeRange 94091 1000).length = 89 := by
  decide +kernel

private theorem block13 : (nearElevenWidePrimeRange 95091 1000).length = 93 := by
  decide +kernel

private theorem block14 : (nearElevenWidePrimeRange 96091 1000).length = 84 := by
  decide +kernel

private theorem block15 : (nearElevenWidePrimeRange 97091 1000).length = 82 := by
  decide +kernel

private theorem block16 : (nearElevenWidePrimeRange 98091 1000).length = 88 := by
  decide +kernel

private theorem block17 : (nearElevenWidePrimeRange 99091 1000).length = 85 := by
  decide +kernel

private theorem block18 : (nearElevenWidePrimeRange 100091 1000).length = 82 := by
  decide +kernel

private theorem block19 : (nearElevenWidePrimeRange 101091 1000).length = 97 := by
  decide +kernel

private theorem block20 : (nearElevenWidePrimeRange 102091 1000).length = 84 := by
  decide +kernel

private theorem block21 : (nearElevenWidePrimeRange 103091 1000).length = 81 := by
  decide +kernel

private theorem block22 : (nearElevenWidePrimeRange 104091 1000).length = 87 := by
  decide +kernel

private theorem block23 : (nearElevenWidePrimeRange 105091 1000).length = 82 := by
  decide +kernel

private theorem block24 : (nearElevenWidePrimeRange 106091 1000).length = 95 := by
  decide +kernel

private theorem block25 : (nearElevenWidePrimeRange 107091 1000).length = 77 := by
  decide +kernel

private theorem block26 : (nearElevenWidePrimeRange 108091 1000).length = 88 := by
  decide +kernel

private theorem block27 : (nearElevenWidePrimeRange 109091 300).length = 28 := by
  decide +kernel

private theorem eleven_wide_prime_count_03LeftLeftLeftRight : (nearElevenWidePrimeRange 83091 2000).length = 170 :=
  wide_prime_count_join (start := 83091) (left := 1000) (right := 1000)
    (middle := 84091) (length := 2000) (countL := 83) (countR := 87)
    (count := 170) rfl rfl rfl block01 block02

private theorem eleven_wide_prime_count_03LeftLeftLeft : (nearElevenWidePrimeRange 82091 3000).length = 257 :=
  wide_prime_count_join (start := 82091) (left := 1000) (right := 2000)
    (middle := 83091) (length := 3000) (countL := 87) (countR := 170)
    (count := 257) rfl rfl rfl block00 eleven_wide_prime_count_03LeftLeftLeftRight

private theorem eleven_wide_prime_count_03LeftLeftRightLeft : (nearElevenWidePrimeRange 85091 2000).length = 172 :=
  wide_prime_count_join (start := 85091) (left := 1000) (right := 1000)
    (middle := 86091) (length := 2000) (countL := 84) (countR := 88)
    (count := 172) rfl rfl rfl block03 block04

private theorem eleven_wide_prime_count_03LeftLeftRightRight : (nearElevenWidePrimeRange 87091 2000).length = 173 :=
  wide_prime_count_join (start := 87091) (left := 1000) (right := 1000)
    (middle := 88091) (length := 2000) (countL := 93) (countR := 80)
    (count := 173) rfl rfl rfl block05 block06

private theorem eleven_wide_prime_count_03LeftLeftRight : (nearElevenWidePrimeRange 85091 4000).length = 345 :=
  wide_prime_count_join (start := 85091) (left := 2000) (right := 2000)
    (middle := 87091) (length := 4000) (countL := 172) (countR := 173)
    (count := 345) rfl rfl rfl eleven_wide_prime_count_03LeftLeftRightLeft eleven_wide_prime_count_03LeftLeftRightRight

private theorem eleven_wide_prime_count_03LeftLeft : (nearElevenWidePrimeRange 82091 7000).length = 602 :=
  wide_prime_count_join (start := 82091) (left := 3000) (right := 4000)
    (middle := 85091) (length := 7000) (countL := 257) (countR := 345)
    (count := 602) rfl rfl rfl eleven_wide_prime_count_03LeftLeftLeft eleven_wide_prime_count_03LeftLeftRight

private theorem eleven_wide_prime_count_03LeftRightLeftRight : (nearElevenWidePrimeRange 90091 2000).length = 168 :=
  wide_prime_count_join (start := 90091) (left := 1000) (right := 1000)
    (middle := 91091) (length := 2000) (countL := 81) (countR := 87)
    (count := 168) rfl rfl rfl block08 block09

private theorem eleven_wide_prime_count_03LeftRightLeft : (nearElevenWidePrimeRange 89091 3000).length = 264 :=
  wide_prime_count_join (start := 89091) (left := 1000) (right := 2000)
    (middle := 90091) (length := 3000) (countL := 96) (countR := 168)
    (count := 264) rfl rfl rfl block07 eleven_wide_prime_count_03LeftRightLeftRight

private theorem eleven_wide_prime_count_03LeftRightRightLeft : (nearElevenWidePrimeRange 92091 2000).length = 183 :=
  wide_prime_count_join (start := 92091) (left := 1000) (right := 1000)
    (middle := 93091) (length := 2000) (countL := 97) (countR := 86)
    (count := 183) rfl rfl rfl block10 block11

private theorem eleven_wide_prime_count_03LeftRightRightRight : (nearElevenWidePrimeRange 94091 2000).length = 182 :=
  wide_prime_count_join (start := 94091) (left := 1000) (right := 1000)
    (middle := 95091) (length := 2000) (countL := 89) (countR := 93)
    (count := 182) rfl rfl rfl block12 block13

private theorem eleven_wide_prime_count_03LeftRightRight : (nearElevenWidePrimeRange 92091 4000).length = 365 :=
  wide_prime_count_join (start := 92091) (left := 2000) (right := 2000)
    (middle := 94091) (length := 4000) (countL := 183) (countR := 182)
    (count := 365) rfl rfl rfl eleven_wide_prime_count_03LeftRightRightLeft eleven_wide_prime_count_03LeftRightRightRight

private theorem eleven_wide_prime_count_03LeftRight : (nearElevenWidePrimeRange 89091 7000).length = 629 :=
  wide_prime_count_join (start := 89091) (left := 3000) (right := 4000)
    (middle := 92091) (length := 7000) (countL := 264) (countR := 365)
    (count := 629) rfl rfl rfl eleven_wide_prime_count_03LeftRightLeft eleven_wide_prime_count_03LeftRightRight

private theorem eleven_wide_prime_count_03Left : (nearElevenWidePrimeRange 82091 14000).length = 1231 :=
  wide_prime_count_join (start := 82091) (left := 7000) (right := 7000)
    (middle := 89091) (length := 14000) (countL := 602) (countR := 629)
    (count := 1231) rfl rfl rfl eleven_wide_prime_count_03LeftLeft eleven_wide_prime_count_03LeftRight

private theorem eleven_wide_prime_count_03RightLeftLeftRight : (nearElevenWidePrimeRange 97091 2000).length = 170 :=
  wide_prime_count_join (start := 97091) (left := 1000) (right := 1000)
    (middle := 98091) (length := 2000) (countL := 82) (countR := 88)
    (count := 170) rfl rfl rfl block15 block16

private theorem eleven_wide_prime_count_03RightLeftLeft : (nearElevenWidePrimeRange 96091 3000).length = 254 :=
  wide_prime_count_join (start := 96091) (left := 1000) (right := 2000)
    (middle := 97091) (length := 3000) (countL := 84) (countR := 170)
    (count := 254) rfl rfl rfl block14 eleven_wide_prime_count_03RightLeftLeftRight

private theorem eleven_wide_prime_count_03RightLeftRightLeft : (nearElevenWidePrimeRange 99091 2000).length = 167 :=
  wide_prime_count_join (start := 99091) (left := 1000) (right := 1000)
    (middle := 100091) (length := 2000) (countL := 85) (countR := 82)
    (count := 167) rfl rfl rfl block17 block18

private theorem eleven_wide_prime_count_03RightLeftRightRight : (nearElevenWidePrimeRange 101091 2000).length = 181 :=
  wide_prime_count_join (start := 101091) (left := 1000) (right := 1000)
    (middle := 102091) (length := 2000) (countL := 97) (countR := 84)
    (count := 181) rfl rfl rfl block19 block20

private theorem eleven_wide_prime_count_03RightLeftRight : (nearElevenWidePrimeRange 99091 4000).length = 348 :=
  wide_prime_count_join (start := 99091) (left := 2000) (right := 2000)
    (middle := 101091) (length := 4000) (countL := 167) (countR := 181)
    (count := 348) rfl rfl rfl eleven_wide_prime_count_03RightLeftRightLeft eleven_wide_prime_count_03RightLeftRightRight

private theorem eleven_wide_prime_count_03RightLeft : (nearElevenWidePrimeRange 96091 7000).length = 602 :=
  wide_prime_count_join (start := 96091) (left := 3000) (right := 4000)
    (middle := 99091) (length := 7000) (countL := 254) (countR := 348)
    (count := 602) rfl rfl rfl eleven_wide_prime_count_03RightLeftLeft eleven_wide_prime_count_03RightLeftRight

private theorem eleven_wide_prime_count_03RightRightLeftRight : (nearElevenWidePrimeRange 104091 2000).length = 169 :=
  wide_prime_count_join (start := 104091) (left := 1000) (right := 1000)
    (middle := 105091) (length := 2000) (countL := 87) (countR := 82)
    (count := 169) rfl rfl rfl block22 block23

private theorem eleven_wide_prime_count_03RightRightLeft : (nearElevenWidePrimeRange 103091 3000).length = 250 :=
  wide_prime_count_join (start := 103091) (left := 1000) (right := 2000)
    (middle := 104091) (length := 3000) (countL := 81) (countR := 169)
    (count := 250) rfl rfl rfl block21 eleven_wide_prime_count_03RightRightLeftRight

private theorem eleven_wide_prime_count_03RightRightRightLeft : (nearElevenWidePrimeRange 106091 2000).length = 172 :=
  wide_prime_count_join (start := 106091) (left := 1000) (right := 1000)
    (middle := 107091) (length := 2000) (countL := 95) (countR := 77)
    (count := 172) rfl rfl rfl block24 block25

private theorem eleven_wide_prime_count_03RightRightRightRight : (nearElevenWidePrimeRange 108091 1300).length = 116 :=
  wide_prime_count_join (start := 108091) (left := 1000) (right := 300)
    (middle := 109091) (length := 1300) (countL := 88) (countR := 28)
    (count := 116) rfl rfl rfl block26 block27

private theorem eleven_wide_prime_count_03RightRightRight : (nearElevenWidePrimeRange 106091 3300).length = 288 :=
  wide_prime_count_join (start := 106091) (left := 2000) (right := 1300)
    (middle := 108091) (length := 3300) (countL := 172) (countR := 116)
    (count := 288) rfl rfl rfl eleven_wide_prime_count_03RightRightRightLeft eleven_wide_prime_count_03RightRightRightRight

private theorem eleven_wide_prime_count_03RightRight : (nearElevenWidePrimeRange 103091 6300).length = 538 :=
  wide_prime_count_join (start := 103091) (left := 3000) (right := 3300)
    (middle := 106091) (length := 6300) (countL := 250) (countR := 288)
    (count := 538) rfl rfl rfl eleven_wide_prime_count_03RightRightLeft eleven_wide_prime_count_03RightRightRight

private theorem eleven_wide_prime_count_03Right : (nearElevenWidePrimeRange 96091 13300).length = 1140 :=
  wide_prime_count_join (start := 96091) (left := 7000) (right := 6300)
    (middle := 103091) (length := 13300) (countL := 602) (countR := 538)
    (count := 1140) rfl rfl rfl eleven_wide_prime_count_03RightLeft eleven_wide_prime_count_03RightRight

theorem eleven_wide_prime_count_03 : (nearElevenWidePrimeRange 82091 27300).length = 2371 :=
  wide_prime_count_join (start := 82091) (left := 14000) (right := 13300)
    (middle := 96091) (length := 27300) (countL := 1231) (countR := 1140)
    (count := 2371) rfl rfl rfl eleven_wide_prime_count_03Left eleven_wide_prime_count_03Right

#print axioms eleven_wide_prime_count_03

end OMA.Erdos1052Z11NearElevenWidePrimeCounts
