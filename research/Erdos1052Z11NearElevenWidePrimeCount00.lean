import Erdos1052Z11NearElevenWidePrimeCountJoin

namespace OMA.Erdos1052Z11NearElevenWidePrimeCounts

open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck (nearElevenWidePrimeRange)

set_option Elab.async false
set_option maxRecDepth 17000
set_option maxHeartbeats 15000000

private theorem block00 : (nearElevenWidePrimeRange 191 1000).length = 153 := by
  decide +kernel

private theorem block01 : (nearElevenWidePrimeRange 1191 1000).length = 132 := by
  decide +kernel

private theorem block02 : (nearElevenWidePrimeRange 2191 1000).length = 124 := by
  decide +kernel

private theorem block03 : (nearElevenWidePrimeRange 3191 1000).length = 123 := by
  decide +kernel

private theorem block04 : (nearElevenWidePrimeRange 4191 1000).length = 117 := by
  decide +kernel

private theorem block05 : (nearElevenWidePrimeRange 5191 1000).length = 113 := by
  decide +kernel

private theorem block06 : (nearElevenWidePrimeRange 6191 1000).length = 114 := by
  decide +kernel

private theorem block07 : (nearElevenWidePrimeRange 7191 1000).length = 109 := by
  decide +kernel

private theorem block08 : (nearElevenWidePrimeRange 8191 1000).length = 112 := by
  decide +kernel

private theorem block09 : (nearElevenWidePrimeRange 9191 1000).length = 112 := by
  decide +kernel

private theorem block10 : (nearElevenWidePrimeRange 10191 1000).length = 104 := by
  decide +kernel

private theorem block11 : (nearElevenWidePrimeRange 11191 1000).length = 102 := by
  decide +kernel

private theorem block12 : (nearElevenWidePrimeRange 12191 1000).length = 113 := by
  decide +kernel

private theorem block13 : (nearElevenWidePrimeRange 13191 1000).length = 99 := by
  decide +kernel

private theorem block14 : (nearElevenWidePrimeRange 14191 1000).length = 104 := by
  decide +kernel

private theorem block15 : (nearElevenWidePrimeRange 15191 1000).length = 109 := by
  decide +kernel

private theorem block16 : (nearElevenWidePrimeRange 16191 1000).length = 97 := by
  decide +kernel

private theorem block17 : (nearElevenWidePrimeRange 17191 1000).length = 104 := by
  decide +kernel

private theorem block18 : (nearElevenWidePrimeRange 18191 1000).length = 93 := by
  decide +kernel

private theorem block19 : (nearElevenWidePrimeRange 19191 1000).length = 108 := by
  decide +kernel

private theorem block20 : (nearElevenWidePrimeRange 20191 1000).length = 98 := by
  decide +kernel

private theorem block21 : (nearElevenWidePrimeRange 21191 1000).length = 106 := by
  decide +kernel

private theorem block22 : (nearElevenWidePrimeRange 22191 1000).length = 99 := by
  decide +kernel

private theorem block23 : (nearElevenWidePrimeRange 23191 1000).length = 105 := by
  decide +kernel

private theorem block24 : (nearElevenWidePrimeRange 24191 1000).length = 89 := by
  decide +kernel

private theorem block25 : (nearElevenWidePrimeRange 25191 1000).length = 98 := by
  decide +kernel

private theorem block26 : (nearElevenWidePrimeRange 26191 1000).length = 98 := by
  decide +kernel

private theorem block27 : (nearElevenWidePrimeRange 27191 300).length = 27 := by
  decide +kernel

private theorem eleven_wide_prime_count_00LeftLeftLeftRight : (nearElevenWidePrimeRange 1191 2000).length = 256 :=
  wide_prime_count_join (start := 1191) (left := 1000) (right := 1000)
    (middle := 2191) (length := 2000) (countL := 132) (countR := 124)
    (count := 256) rfl rfl rfl block01 block02

private theorem eleven_wide_prime_count_00LeftLeftLeft : (nearElevenWidePrimeRange 191 3000).length = 409 :=
  wide_prime_count_join (start := 191) (left := 1000) (right := 2000)
    (middle := 1191) (length := 3000) (countL := 153) (countR := 256)
    (count := 409) rfl rfl rfl block00 eleven_wide_prime_count_00LeftLeftLeftRight

private theorem eleven_wide_prime_count_00LeftLeftRightLeft : (nearElevenWidePrimeRange 3191 2000).length = 240 :=
  wide_prime_count_join (start := 3191) (left := 1000) (right := 1000)
    (middle := 4191) (length := 2000) (countL := 123) (countR := 117)
    (count := 240) rfl rfl rfl block03 block04

private theorem eleven_wide_prime_count_00LeftLeftRightRight : (nearElevenWidePrimeRange 5191 2000).length = 227 :=
  wide_prime_count_join (start := 5191) (left := 1000) (right := 1000)
    (middle := 6191) (length := 2000) (countL := 113) (countR := 114)
    (count := 227) rfl rfl rfl block05 block06

private theorem eleven_wide_prime_count_00LeftLeftRight : (nearElevenWidePrimeRange 3191 4000).length = 467 :=
  wide_prime_count_join (start := 3191) (left := 2000) (right := 2000)
    (middle := 5191) (length := 4000) (countL := 240) (countR := 227)
    (count := 467) rfl rfl rfl eleven_wide_prime_count_00LeftLeftRightLeft eleven_wide_prime_count_00LeftLeftRightRight

private theorem eleven_wide_prime_count_00LeftLeft : (nearElevenWidePrimeRange 191 7000).length = 876 :=
  wide_prime_count_join (start := 191) (left := 3000) (right := 4000)
    (middle := 3191) (length := 7000) (countL := 409) (countR := 467)
    (count := 876) rfl rfl rfl eleven_wide_prime_count_00LeftLeftLeft eleven_wide_prime_count_00LeftLeftRight

private theorem eleven_wide_prime_count_00LeftRightLeftRight : (nearElevenWidePrimeRange 8191 2000).length = 224 :=
  wide_prime_count_join (start := 8191) (left := 1000) (right := 1000)
    (middle := 9191) (length := 2000) (countL := 112) (countR := 112)
    (count := 224) rfl rfl rfl block08 block09

private theorem eleven_wide_prime_count_00LeftRightLeft : (nearElevenWidePrimeRange 7191 3000).length = 333 :=
  wide_prime_count_join (start := 7191) (left := 1000) (right := 2000)
    (middle := 8191) (length := 3000) (countL := 109) (countR := 224)
    (count := 333) rfl rfl rfl block07 eleven_wide_prime_count_00LeftRightLeftRight

private theorem eleven_wide_prime_count_00LeftRightRightLeft : (nearElevenWidePrimeRange 10191 2000).length = 206 :=
  wide_prime_count_join (start := 10191) (left := 1000) (right := 1000)
    (middle := 11191) (length := 2000) (countL := 104) (countR := 102)
    (count := 206) rfl rfl rfl block10 block11

private theorem eleven_wide_prime_count_00LeftRightRightRight : (nearElevenWidePrimeRange 12191 2000).length = 212 :=
  wide_prime_count_join (start := 12191) (left := 1000) (right := 1000)
    (middle := 13191) (length := 2000) (countL := 113) (countR := 99)
    (count := 212) rfl rfl rfl block12 block13

private theorem eleven_wide_prime_count_00LeftRightRight : (nearElevenWidePrimeRange 10191 4000).length = 418 :=
  wide_prime_count_join (start := 10191) (left := 2000) (right := 2000)
    (middle := 12191) (length := 4000) (countL := 206) (countR := 212)
    (count := 418) rfl rfl rfl eleven_wide_prime_count_00LeftRightRightLeft eleven_wide_prime_count_00LeftRightRightRight

private theorem eleven_wide_prime_count_00LeftRight : (nearElevenWidePrimeRange 7191 7000).length = 751 :=
  wide_prime_count_join (start := 7191) (left := 3000) (right := 4000)
    (middle := 10191) (length := 7000) (countL := 333) (countR := 418)
    (count := 751) rfl rfl rfl eleven_wide_prime_count_00LeftRightLeft eleven_wide_prime_count_00LeftRightRight

private theorem eleven_wide_prime_count_00Left : (nearElevenWidePrimeRange 191 14000).length = 1627 :=
  wide_prime_count_join (start := 191) (left := 7000) (right := 7000)
    (middle := 7191) (length := 14000) (countL := 876) (countR := 751)
    (count := 1627) rfl rfl rfl eleven_wide_prime_count_00LeftLeft eleven_wide_prime_count_00LeftRight

private theorem eleven_wide_prime_count_00RightLeftLeftRight : (nearElevenWidePrimeRange 15191 2000).length = 206 :=
  wide_prime_count_join (start := 15191) (left := 1000) (right := 1000)
    (middle := 16191) (length := 2000) (countL := 109) (countR := 97)
    (count := 206) rfl rfl rfl block15 block16

private theorem eleven_wide_prime_count_00RightLeftLeft : (nearElevenWidePrimeRange 14191 3000).length = 310 :=
  wide_prime_count_join (start := 14191) (left := 1000) (right := 2000)
    (middle := 15191) (length := 3000) (countL := 104) (countR := 206)
    (count := 310) rfl rfl rfl block14 eleven_wide_prime_count_00RightLeftLeftRight

private theorem eleven_wide_prime_count_00RightLeftRightLeft : (nearElevenWidePrimeRange 17191 2000).length = 197 :=
  wide_prime_count_join (start := 17191) (left := 1000) (right := 1000)
    (middle := 18191) (length := 2000) (countL := 104) (countR := 93)
    (count := 197) rfl rfl rfl block17 block18

private theorem eleven_wide_prime_count_00RightLeftRightRight : (nearElevenWidePrimeRange 19191 2000).length = 206 :=
  wide_prime_count_join (start := 19191) (left := 1000) (right := 1000)
    (middle := 20191) (length := 2000) (countL := 108) (countR := 98)
    (count := 206) rfl rfl rfl block19 block20

private theorem eleven_wide_prime_count_00RightLeftRight : (nearElevenWidePrimeRange 17191 4000).length = 403 :=
  wide_prime_count_join (start := 17191) (left := 2000) (right := 2000)
    (middle := 19191) (length := 4000) (countL := 197) (countR := 206)
    (count := 403) rfl rfl rfl eleven_wide_prime_count_00RightLeftRightLeft eleven_wide_prime_count_00RightLeftRightRight

private theorem eleven_wide_prime_count_00RightLeft : (nearElevenWidePrimeRange 14191 7000).length = 713 :=
  wide_prime_count_join (start := 14191) (left := 3000) (right := 4000)
    (middle := 17191) (length := 7000) (countL := 310) (countR := 403)
    (count := 713) rfl rfl rfl eleven_wide_prime_count_00RightLeftLeft eleven_wide_prime_count_00RightLeftRight

private theorem eleven_wide_prime_count_00RightRightLeftRight : (nearElevenWidePrimeRange 22191 2000).length = 204 :=
  wide_prime_count_join (start := 22191) (left := 1000) (right := 1000)
    (middle := 23191) (length := 2000) (countL := 99) (countR := 105)
    (count := 204) rfl rfl rfl block22 block23

private theorem eleven_wide_prime_count_00RightRightLeft : (nearElevenWidePrimeRange 21191 3000).length = 310 :=
  wide_prime_count_join (start := 21191) (left := 1000) (right := 2000)
    (middle := 22191) (length := 3000) (countL := 106) (countR := 204)
    (count := 310) rfl rfl rfl block21 eleven_wide_prime_count_00RightRightLeftRight

private theorem eleven_wide_prime_count_00RightRightRightLeft : (nearElevenWidePrimeRange 24191 2000).length = 187 :=
  wide_prime_count_join (start := 24191) (left := 1000) (right := 1000)
    (middle := 25191) (length := 2000) (countL := 89) (countR := 98)
    (count := 187) rfl rfl rfl block24 block25

private theorem eleven_wide_prime_count_00RightRightRightRight : (nearElevenWidePrimeRange 26191 1300).length = 125 :=
  wide_prime_count_join (start := 26191) (left := 1000) (right := 300)
    (middle := 27191) (length := 1300) (countL := 98) (countR := 27)
    (count := 125) rfl rfl rfl block26 block27

private theorem eleven_wide_prime_count_00RightRightRight : (nearElevenWidePrimeRange 24191 3300).length = 312 :=
  wide_prime_count_join (start := 24191) (left := 2000) (right := 1300)
    (middle := 26191) (length := 3300) (countL := 187) (countR := 125)
    (count := 312) rfl rfl rfl eleven_wide_prime_count_00RightRightRightLeft eleven_wide_prime_count_00RightRightRightRight

private theorem eleven_wide_prime_count_00RightRight : (nearElevenWidePrimeRange 21191 6300).length = 622 :=
  wide_prime_count_join (start := 21191) (left := 3000) (right := 3300)
    (middle := 24191) (length := 6300) (countL := 310) (countR := 312)
    (count := 622) rfl rfl rfl eleven_wide_prime_count_00RightRightLeft eleven_wide_prime_count_00RightRightRight

private theorem eleven_wide_prime_count_00Right : (nearElevenWidePrimeRange 14191 13300).length = 1335 :=
  wide_prime_count_join (start := 14191) (left := 7000) (right := 6300)
    (middle := 21191) (length := 13300) (countL := 713) (countR := 622)
    (count := 1335) rfl rfl rfl eleven_wide_prime_count_00RightLeft eleven_wide_prime_count_00RightRight

theorem eleven_wide_prime_count_00 : (nearElevenWidePrimeRange 191 27300).length = 2962 :=
  wide_prime_count_join (start := 191) (left := 14000) (right := 13300)
    (middle := 14191) (length := 27300) (countL := 1627) (countR := 1335)
    (count := 2962) rfl rfl rfl eleven_wide_prime_count_00Left eleven_wide_prime_count_00Right

#print axioms eleven_wide_prime_count_00

end OMA.Erdos1052Z11NearElevenWidePrimeCounts
