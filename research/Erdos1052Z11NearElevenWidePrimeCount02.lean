import Erdos1052Z11NearElevenWidePrimeCountJoin

namespace OMA.Erdos1052Z11NearElevenWidePrimeCounts

open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck (nearElevenWidePrimeRange)

set_option Elab.async false
set_option maxRecDepth 17000
set_option maxHeartbeats 15000000

private theorem block00 : (nearElevenWidePrimeRange 54791 1000).length = 85 := by
  decide +kernel

private theorem block01 : (nearElevenWidePrimeRange 55791 1000).length = 99 := by
  decide +kernel

private theorem block02 : (nearElevenWidePrimeRange 56791 1000).length = 96 := by
  decide +kernel

private theorem block03 : (nearElevenWidePrimeRange 57791 1000).length = 94 := by
  decide +kernel

private theorem block04 : (nearElevenWidePrimeRange 58791 1000).length = 95 := by
  decide +kernel

private theorem block05 : (nearElevenWidePrimeRange 59791 1000).length = 85 := by
  decide +kernel

private theorem block06 : (nearElevenWidePrimeRange 60791 1000).length = 87 := by
  decide +kernel

private theorem block07 : (nearElevenWidePrimeRange 61791 1000).length = 85 := by
  decide +kernel

private theorem block08 : (nearElevenWidePrimeRange 62791 1000).length = 96 := by
  decide +kernel

private theorem block09 : (nearElevenWidePrimeRange 63791 1000).length = 80 := by
  decide +kernel

private theorem block10 : (nearElevenWidePrimeRange 64791 1000).length = 96 := by
  decide +kernel

private theorem block11 : (nearElevenWidePrimeRange 65791 1000).length = 83 := by
  decide +kernel

private theorem block12 : (nearElevenWidePrimeRange 66791 1000).length = 98 := by
  decide +kernel

private theorem block13 : (nearElevenWidePrimeRange 67791 1000).length = 84 := by
  decide +kernel

private theorem block14 : (nearElevenWidePrimeRange 68791 1000).length = 81 := by
  decide +kernel

private theorem block15 : (nearElevenWidePrimeRange 69791 1000).length = 91 := by
  decide +kernel

private theorem block16 : (nearElevenWidePrimeRange 70791 1000).length = 96 := by
  decide +kernel

private theorem block17 : (nearElevenWidePrimeRange 71791 1000).length = 92 := by
  decide +kernel

private theorem block18 : (nearElevenWidePrimeRange 72791 1000).length = 88 := by
  decide +kernel

private theorem block19 : (nearElevenWidePrimeRange 73791 1000).length = 90 := by
  decide +kernel

private theorem block20 : (nearElevenWidePrimeRange 74791 1000).length = 92 := by
  decide +kernel

private theorem block21 : (nearElevenWidePrimeRange 75791 1000).length = 83 := by
  decide +kernel

private theorem block22 : (nearElevenWidePrimeRange 76791 1000).length = 96 := by
  decide +kernel

private theorem block23 : (nearElevenWidePrimeRange 77791 1000).length = 81 := by
  decide +kernel

private theorem block24 : (nearElevenWidePrimeRange 78791 1000).length = 86 := by
  decide +kernel

private theorem block25 : (nearElevenWidePrimeRange 79791 1000).length = 95 := by
  decide +kernel

private theorem block26 : (nearElevenWidePrimeRange 80791 1000).length = 91 := by
  decide +kernel

private theorem block27 : (nearElevenWidePrimeRange 81791 300).length = 29 := by
  decide +kernel

private theorem eleven_wide_prime_count_02LeftLeftLeftRight : (nearElevenWidePrimeRange 55791 2000).length = 195 :=
  wide_prime_count_join (start := 55791) (left := 1000) (right := 1000)
    (middle := 56791) (length := 2000) (countL := 99) (countR := 96)
    (count := 195) rfl rfl rfl block01 block02

private theorem eleven_wide_prime_count_02LeftLeftLeft : (nearElevenWidePrimeRange 54791 3000).length = 280 :=
  wide_prime_count_join (start := 54791) (left := 1000) (right := 2000)
    (middle := 55791) (length := 3000) (countL := 85) (countR := 195)
    (count := 280) rfl rfl rfl block00 eleven_wide_prime_count_02LeftLeftLeftRight

private theorem eleven_wide_prime_count_02LeftLeftRightLeft : (nearElevenWidePrimeRange 57791 2000).length = 189 :=
  wide_prime_count_join (start := 57791) (left := 1000) (right := 1000)
    (middle := 58791) (length := 2000) (countL := 94) (countR := 95)
    (count := 189) rfl rfl rfl block03 block04

private theorem eleven_wide_prime_count_02LeftLeftRightRight : (nearElevenWidePrimeRange 59791 2000).length = 172 :=
  wide_prime_count_join (start := 59791) (left := 1000) (right := 1000)
    (middle := 60791) (length := 2000) (countL := 85) (countR := 87)
    (count := 172) rfl rfl rfl block05 block06

private theorem eleven_wide_prime_count_02LeftLeftRight : (nearElevenWidePrimeRange 57791 4000).length = 361 :=
  wide_prime_count_join (start := 57791) (left := 2000) (right := 2000)
    (middle := 59791) (length := 4000) (countL := 189) (countR := 172)
    (count := 361) rfl rfl rfl eleven_wide_prime_count_02LeftLeftRightLeft eleven_wide_prime_count_02LeftLeftRightRight

private theorem eleven_wide_prime_count_02LeftLeft : (nearElevenWidePrimeRange 54791 7000).length = 641 :=
  wide_prime_count_join (start := 54791) (left := 3000) (right := 4000)
    (middle := 57791) (length := 7000) (countL := 280) (countR := 361)
    (count := 641) rfl rfl rfl eleven_wide_prime_count_02LeftLeftLeft eleven_wide_prime_count_02LeftLeftRight

private theorem eleven_wide_prime_count_02LeftRightLeftRight : (nearElevenWidePrimeRange 62791 2000).length = 176 :=
  wide_prime_count_join (start := 62791) (left := 1000) (right := 1000)
    (middle := 63791) (length := 2000) (countL := 96) (countR := 80)
    (count := 176) rfl rfl rfl block08 block09

private theorem eleven_wide_prime_count_02LeftRightLeft : (nearElevenWidePrimeRange 61791 3000).length = 261 :=
  wide_prime_count_join (start := 61791) (left := 1000) (right := 2000)
    (middle := 62791) (length := 3000) (countL := 85) (countR := 176)
    (count := 261) rfl rfl rfl block07 eleven_wide_prime_count_02LeftRightLeftRight

private theorem eleven_wide_prime_count_02LeftRightRightLeft : (nearElevenWidePrimeRange 64791 2000).length = 179 :=
  wide_prime_count_join (start := 64791) (left := 1000) (right := 1000)
    (middle := 65791) (length := 2000) (countL := 96) (countR := 83)
    (count := 179) rfl rfl rfl block10 block11

private theorem eleven_wide_prime_count_02LeftRightRightRight : (nearElevenWidePrimeRange 66791 2000).length = 182 :=
  wide_prime_count_join (start := 66791) (left := 1000) (right := 1000)
    (middle := 67791) (length := 2000) (countL := 98) (countR := 84)
    (count := 182) rfl rfl rfl block12 block13

private theorem eleven_wide_prime_count_02LeftRightRight : (nearElevenWidePrimeRange 64791 4000).length = 361 :=
  wide_prime_count_join (start := 64791) (left := 2000) (right := 2000)
    (middle := 66791) (length := 4000) (countL := 179) (countR := 182)
    (count := 361) rfl rfl rfl eleven_wide_prime_count_02LeftRightRightLeft eleven_wide_prime_count_02LeftRightRightRight

private theorem eleven_wide_prime_count_02LeftRight : (nearElevenWidePrimeRange 61791 7000).length = 622 :=
  wide_prime_count_join (start := 61791) (left := 3000) (right := 4000)
    (middle := 64791) (length := 7000) (countL := 261) (countR := 361)
    (count := 622) rfl rfl rfl eleven_wide_prime_count_02LeftRightLeft eleven_wide_prime_count_02LeftRightRight

private theorem eleven_wide_prime_count_02Left : (nearElevenWidePrimeRange 54791 14000).length = 1263 :=
  wide_prime_count_join (start := 54791) (left := 7000) (right := 7000)
    (middle := 61791) (length := 14000) (countL := 641) (countR := 622)
    (count := 1263) rfl rfl rfl eleven_wide_prime_count_02LeftLeft eleven_wide_prime_count_02LeftRight

private theorem eleven_wide_prime_count_02RightLeftLeftRight : (nearElevenWidePrimeRange 69791 2000).length = 187 :=
  wide_prime_count_join (start := 69791) (left := 1000) (right := 1000)
    (middle := 70791) (length := 2000) (countL := 91) (countR := 96)
    (count := 187) rfl rfl rfl block15 block16

private theorem eleven_wide_prime_count_02RightLeftLeft : (nearElevenWidePrimeRange 68791 3000).length = 268 :=
  wide_prime_count_join (start := 68791) (left := 1000) (right := 2000)
    (middle := 69791) (length := 3000) (countL := 81) (countR := 187)
    (count := 268) rfl rfl rfl block14 eleven_wide_prime_count_02RightLeftLeftRight

private theorem eleven_wide_prime_count_02RightLeftRightLeft : (nearElevenWidePrimeRange 71791 2000).length = 180 :=
  wide_prime_count_join (start := 71791) (left := 1000) (right := 1000)
    (middle := 72791) (length := 2000) (countL := 92) (countR := 88)
    (count := 180) rfl rfl rfl block17 block18

private theorem eleven_wide_prime_count_02RightLeftRightRight : (nearElevenWidePrimeRange 73791 2000).length = 182 :=
  wide_prime_count_join (start := 73791) (left := 1000) (right := 1000)
    (middle := 74791) (length := 2000) (countL := 90) (countR := 92)
    (count := 182) rfl rfl rfl block19 block20

private theorem eleven_wide_prime_count_02RightLeftRight : (nearElevenWidePrimeRange 71791 4000).length = 362 :=
  wide_prime_count_join (start := 71791) (left := 2000) (right := 2000)
    (middle := 73791) (length := 4000) (countL := 180) (countR := 182)
    (count := 362) rfl rfl rfl eleven_wide_prime_count_02RightLeftRightLeft eleven_wide_prime_count_02RightLeftRightRight

private theorem eleven_wide_prime_count_02RightLeft : (nearElevenWidePrimeRange 68791 7000).length = 630 :=
  wide_prime_count_join (start := 68791) (left := 3000) (right := 4000)
    (middle := 71791) (length := 7000) (countL := 268) (countR := 362)
    (count := 630) rfl rfl rfl eleven_wide_prime_count_02RightLeftLeft eleven_wide_prime_count_02RightLeftRight

private theorem eleven_wide_prime_count_02RightRightLeftRight : (nearElevenWidePrimeRange 76791 2000).length = 177 :=
  wide_prime_count_join (start := 76791) (left := 1000) (right := 1000)
    (middle := 77791) (length := 2000) (countL := 96) (countR := 81)
    (count := 177) rfl rfl rfl block22 block23

private theorem eleven_wide_prime_count_02RightRightLeft : (nearElevenWidePrimeRange 75791 3000).length = 260 :=
  wide_prime_count_join (start := 75791) (left := 1000) (right := 2000)
    (middle := 76791) (length := 3000) (countL := 83) (countR := 177)
    (count := 260) rfl rfl rfl block21 eleven_wide_prime_count_02RightRightLeftRight

private theorem eleven_wide_prime_count_02RightRightRightLeft : (nearElevenWidePrimeRange 78791 2000).length = 181 :=
  wide_prime_count_join (start := 78791) (left := 1000) (right := 1000)
    (middle := 79791) (length := 2000) (countL := 86) (countR := 95)
    (count := 181) rfl rfl rfl block24 block25

private theorem eleven_wide_prime_count_02RightRightRightRight : (nearElevenWidePrimeRange 80791 1300).length = 120 :=
  wide_prime_count_join (start := 80791) (left := 1000) (right := 300)
    (middle := 81791) (length := 1300) (countL := 91) (countR := 29)
    (count := 120) rfl rfl rfl block26 block27

private theorem eleven_wide_prime_count_02RightRightRight : (nearElevenWidePrimeRange 78791 3300).length = 301 :=
  wide_prime_count_join (start := 78791) (left := 2000) (right := 1300)
    (middle := 80791) (length := 3300) (countL := 181) (countR := 120)
    (count := 301) rfl rfl rfl eleven_wide_prime_count_02RightRightRightLeft eleven_wide_prime_count_02RightRightRightRight

private theorem eleven_wide_prime_count_02RightRight : (nearElevenWidePrimeRange 75791 6300).length = 561 :=
  wide_prime_count_join (start := 75791) (left := 3000) (right := 3300)
    (middle := 78791) (length := 6300) (countL := 260) (countR := 301)
    (count := 561) rfl rfl rfl eleven_wide_prime_count_02RightRightLeft eleven_wide_prime_count_02RightRightRight

private theorem eleven_wide_prime_count_02Right : (nearElevenWidePrimeRange 68791 13300).length = 1191 :=
  wide_prime_count_join (start := 68791) (left := 7000) (right := 6300)
    (middle := 75791) (length := 13300) (countL := 630) (countR := 561)
    (count := 1191) rfl rfl rfl eleven_wide_prime_count_02RightLeft eleven_wide_prime_count_02RightRight

theorem eleven_wide_prime_count_02 : (nearElevenWidePrimeRange 54791 27300).length = 2454 :=
  wide_prime_count_join (start := 54791) (left := 14000) (right := 13300)
    (middle := 68791) (length := 27300) (countL := 1263) (countR := 1191)
    (count := 2454) rfl rfl rfl eleven_wide_prime_count_02Left eleven_wide_prime_count_02Right

#print axioms eleven_wide_prime_count_02

end OMA.Erdos1052Z11NearElevenWidePrimeCounts
