import Erdos1052Z11NearElevenWidePrimeCountJoin

namespace OMA.Erdos1052Z11NearElevenWidePrimeCounts

open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck (nearElevenWidePrimeRange)

set_option Elab.async false
set_option maxRecDepth 17000
set_option maxHeartbeats 15000000

private theorem block00 : (nearElevenWidePrimeRange 163991 1000).length = 79 := by
  decide +kernel

private theorem block01 : (nearElevenWidePrimeRange 164991 1000).length = 81 := by
  decide +kernel

private theorem block02 : (nearElevenWidePrimeRange 165991 1000).length = 81 := by
  decide +kernel

private theorem block03 : (nearElevenWidePrimeRange 166991 1000).length = 83 := by
  decide +kernel

private theorem block04 : (nearElevenWidePrimeRange 167991 1000).length = 72 := by
  decide +kernel

private theorem block05 : (nearElevenWidePrimeRange 168991 1000).length = 87 := by
  decide +kernel

private theorem block06 : (nearElevenWidePrimeRange 169991 1000).length = 88 := by
  decide +kernel

private theorem block07 : (nearElevenWidePrimeRange 170991 1000).length = 81 := by
  decide +kernel

private theorem block08 : (nearElevenWidePrimeRange 171991 1000).length = 87 := by
  decide +kernel

private theorem block09 : (nearElevenWidePrimeRange 172991 1000).length = 80 := by
  decide +kernel

private theorem block10 : (nearElevenWidePrimeRange 173991 1000).length = 83 := by
  decide +kernel

private theorem block11 : (nearElevenWidePrimeRange 174991 1000).length = 74 := by
  decide +kernel

private theorem block12 : (nearElevenWidePrimeRange 175991 1000).length = 97 := by
  decide +kernel

private theorem block13 : (nearElevenWidePrimeRange 176991 1000).length = 73 := by
  decide +kernel

private theorem block14 : (nearElevenWidePrimeRange 177991 1000).length = 89 := by
  decide +kernel

private theorem block15 : (nearElevenWidePrimeRange 178991 1000).length = 93 := by
  decide +kernel

private theorem block16 : (nearElevenWidePrimeRange 179991 1000).length = 72 := by
  decide +kernel

private theorem block17 : (nearElevenWidePrimeRange 180991 1000).length = 78 := by
  decide +kernel

private theorem block18 : (nearElevenWidePrimeRange 181991 1000).length = 91 := by
  decide +kernel

private theorem block19 : (nearElevenWidePrimeRange 182991 1000).length = 80 := by
  decide +kernel

private theorem block20 : (nearElevenWidePrimeRange 183991 1000).length = 80 := by
  decide +kernel

private theorem block21 : (nearElevenWidePrimeRange 184991 1000).length = 93 := by
  decide +kernel

private theorem block22 : (nearElevenWidePrimeRange 185991 1000).length = 80 := by
  decide +kernel

private theorem block23 : (nearElevenWidePrimeRange 186991 1000).length = 87 := by
  decide +kernel

private theorem block24 : (nearElevenWidePrimeRange 187991 1000).length = 79 := by
  decide +kernel

private theorem block25 : (nearElevenWidePrimeRange 188991 1000).length = 88 := by
  decide +kernel

private theorem block26 : (nearElevenWidePrimeRange 189991 1000).length = 75 := by
  decide +kernel

private theorem block27 : (nearElevenWidePrimeRange 190991 300).length = 24 := by
  decide +kernel

private theorem eleven_wide_prime_count_06LeftLeftLeftRight : (nearElevenWidePrimeRange 164991 2000).length = 162 :=
  wide_prime_count_join (start := 164991) (left := 1000) (right := 1000)
    (middle := 165991) (length := 2000) (countL := 81) (countR := 81)
    (count := 162) rfl rfl rfl block01 block02

private theorem eleven_wide_prime_count_06LeftLeftLeft : (nearElevenWidePrimeRange 163991 3000).length = 241 :=
  wide_prime_count_join (start := 163991) (left := 1000) (right := 2000)
    (middle := 164991) (length := 3000) (countL := 79) (countR := 162)
    (count := 241) rfl rfl rfl block00 eleven_wide_prime_count_06LeftLeftLeftRight

private theorem eleven_wide_prime_count_06LeftLeftRightLeft : (nearElevenWidePrimeRange 166991 2000).length = 155 :=
  wide_prime_count_join (start := 166991) (left := 1000) (right := 1000)
    (middle := 167991) (length := 2000) (countL := 83) (countR := 72)
    (count := 155) rfl rfl rfl block03 block04

private theorem eleven_wide_prime_count_06LeftLeftRightRight : (nearElevenWidePrimeRange 168991 2000).length = 175 :=
  wide_prime_count_join (start := 168991) (left := 1000) (right := 1000)
    (middle := 169991) (length := 2000) (countL := 87) (countR := 88)
    (count := 175) rfl rfl rfl block05 block06

private theorem eleven_wide_prime_count_06LeftLeftRight : (nearElevenWidePrimeRange 166991 4000).length = 330 :=
  wide_prime_count_join (start := 166991) (left := 2000) (right := 2000)
    (middle := 168991) (length := 4000) (countL := 155) (countR := 175)
    (count := 330) rfl rfl rfl eleven_wide_prime_count_06LeftLeftRightLeft eleven_wide_prime_count_06LeftLeftRightRight

private theorem eleven_wide_prime_count_06LeftLeft : (nearElevenWidePrimeRange 163991 7000).length = 571 :=
  wide_prime_count_join (start := 163991) (left := 3000) (right := 4000)
    (middle := 166991) (length := 7000) (countL := 241) (countR := 330)
    (count := 571) rfl rfl rfl eleven_wide_prime_count_06LeftLeftLeft eleven_wide_prime_count_06LeftLeftRight

private theorem eleven_wide_prime_count_06LeftRightLeftRight : (nearElevenWidePrimeRange 171991 2000).length = 167 :=
  wide_prime_count_join (start := 171991) (left := 1000) (right := 1000)
    (middle := 172991) (length := 2000) (countL := 87) (countR := 80)
    (count := 167) rfl rfl rfl block08 block09

private theorem eleven_wide_prime_count_06LeftRightLeft : (nearElevenWidePrimeRange 170991 3000).length = 248 :=
  wide_prime_count_join (start := 170991) (left := 1000) (right := 2000)
    (middle := 171991) (length := 3000) (countL := 81) (countR := 167)
    (count := 248) rfl rfl rfl block07 eleven_wide_prime_count_06LeftRightLeftRight

private theorem eleven_wide_prime_count_06LeftRightRightLeft : (nearElevenWidePrimeRange 173991 2000).length = 157 :=
  wide_prime_count_join (start := 173991) (left := 1000) (right := 1000)
    (middle := 174991) (length := 2000) (countL := 83) (countR := 74)
    (count := 157) rfl rfl rfl block10 block11

private theorem eleven_wide_prime_count_06LeftRightRightRight : (nearElevenWidePrimeRange 175991 2000).length = 170 :=
  wide_prime_count_join (start := 175991) (left := 1000) (right := 1000)
    (middle := 176991) (length := 2000) (countL := 97) (countR := 73)
    (count := 170) rfl rfl rfl block12 block13

private theorem eleven_wide_prime_count_06LeftRightRight : (nearElevenWidePrimeRange 173991 4000).length = 327 :=
  wide_prime_count_join (start := 173991) (left := 2000) (right := 2000)
    (middle := 175991) (length := 4000) (countL := 157) (countR := 170)
    (count := 327) rfl rfl rfl eleven_wide_prime_count_06LeftRightRightLeft eleven_wide_prime_count_06LeftRightRightRight

private theorem eleven_wide_prime_count_06LeftRight : (nearElevenWidePrimeRange 170991 7000).length = 575 :=
  wide_prime_count_join (start := 170991) (left := 3000) (right := 4000)
    (middle := 173991) (length := 7000) (countL := 248) (countR := 327)
    (count := 575) rfl rfl rfl eleven_wide_prime_count_06LeftRightLeft eleven_wide_prime_count_06LeftRightRight

private theorem eleven_wide_prime_count_06Left : (nearElevenWidePrimeRange 163991 14000).length = 1146 :=
  wide_prime_count_join (start := 163991) (left := 7000) (right := 7000)
    (middle := 170991) (length := 14000) (countL := 571) (countR := 575)
    (count := 1146) rfl rfl rfl eleven_wide_prime_count_06LeftLeft eleven_wide_prime_count_06LeftRight

private theorem eleven_wide_prime_count_06RightLeftLeftRight : (nearElevenWidePrimeRange 178991 2000).length = 165 :=
  wide_prime_count_join (start := 178991) (left := 1000) (right := 1000)
    (middle := 179991) (length := 2000) (countL := 93) (countR := 72)
    (count := 165) rfl rfl rfl block15 block16

private theorem eleven_wide_prime_count_06RightLeftLeft : (nearElevenWidePrimeRange 177991 3000).length = 254 :=
  wide_prime_count_join (start := 177991) (left := 1000) (right := 2000)
    (middle := 178991) (length := 3000) (countL := 89) (countR := 165)
    (count := 254) rfl rfl rfl block14 eleven_wide_prime_count_06RightLeftLeftRight

private theorem eleven_wide_prime_count_06RightLeftRightLeft : (nearElevenWidePrimeRange 180991 2000).length = 169 :=
  wide_prime_count_join (start := 180991) (left := 1000) (right := 1000)
    (middle := 181991) (length := 2000) (countL := 78) (countR := 91)
    (count := 169) rfl rfl rfl block17 block18

private theorem eleven_wide_prime_count_06RightLeftRightRight : (nearElevenWidePrimeRange 182991 2000).length = 160 :=
  wide_prime_count_join (start := 182991) (left := 1000) (right := 1000)
    (middle := 183991) (length := 2000) (countL := 80) (countR := 80)
    (count := 160) rfl rfl rfl block19 block20

private theorem eleven_wide_prime_count_06RightLeftRight : (nearElevenWidePrimeRange 180991 4000).length = 329 :=
  wide_prime_count_join (start := 180991) (left := 2000) (right := 2000)
    (middle := 182991) (length := 4000) (countL := 169) (countR := 160)
    (count := 329) rfl rfl rfl eleven_wide_prime_count_06RightLeftRightLeft eleven_wide_prime_count_06RightLeftRightRight

private theorem eleven_wide_prime_count_06RightLeft : (nearElevenWidePrimeRange 177991 7000).length = 583 :=
  wide_prime_count_join (start := 177991) (left := 3000) (right := 4000)
    (middle := 180991) (length := 7000) (countL := 254) (countR := 329)
    (count := 583) rfl rfl rfl eleven_wide_prime_count_06RightLeftLeft eleven_wide_prime_count_06RightLeftRight

private theorem eleven_wide_prime_count_06RightRightLeftRight : (nearElevenWidePrimeRange 185991 2000).length = 167 :=
  wide_prime_count_join (start := 185991) (left := 1000) (right := 1000)
    (middle := 186991) (length := 2000) (countL := 80) (countR := 87)
    (count := 167) rfl rfl rfl block22 block23

private theorem eleven_wide_prime_count_06RightRightLeft : (nearElevenWidePrimeRange 184991 3000).length = 260 :=
  wide_prime_count_join (start := 184991) (left := 1000) (right := 2000)
    (middle := 185991) (length := 3000) (countL := 93) (countR := 167)
    (count := 260) rfl rfl rfl block21 eleven_wide_prime_count_06RightRightLeftRight

private theorem eleven_wide_prime_count_06RightRightRightLeft : (nearElevenWidePrimeRange 187991 2000).length = 167 :=
  wide_prime_count_join (start := 187991) (left := 1000) (right := 1000)
    (middle := 188991) (length := 2000) (countL := 79) (countR := 88)
    (count := 167) rfl rfl rfl block24 block25

private theorem eleven_wide_prime_count_06RightRightRightRight : (nearElevenWidePrimeRange 189991 1300).length = 99 :=
  wide_prime_count_join (start := 189991) (left := 1000) (right := 300)
    (middle := 190991) (length := 1300) (countL := 75) (countR := 24)
    (count := 99) rfl rfl rfl block26 block27

private theorem eleven_wide_prime_count_06RightRightRight : (nearElevenWidePrimeRange 187991 3300).length = 266 :=
  wide_prime_count_join (start := 187991) (left := 2000) (right := 1300)
    (middle := 189991) (length := 3300) (countL := 167) (countR := 99)
    (count := 266) rfl rfl rfl eleven_wide_prime_count_06RightRightRightLeft eleven_wide_prime_count_06RightRightRightRight

private theorem eleven_wide_prime_count_06RightRight : (nearElevenWidePrimeRange 184991 6300).length = 526 :=
  wide_prime_count_join (start := 184991) (left := 3000) (right := 3300)
    (middle := 187991) (length := 6300) (countL := 260) (countR := 266)
    (count := 526) rfl rfl rfl eleven_wide_prime_count_06RightRightLeft eleven_wide_prime_count_06RightRightRight

private theorem eleven_wide_prime_count_06Right : (nearElevenWidePrimeRange 177991 13300).length = 1109 :=
  wide_prime_count_join (start := 177991) (left := 7000) (right := 6300)
    (middle := 184991) (length := 13300) (countL := 583) (countR := 526)
    (count := 1109) rfl rfl rfl eleven_wide_prime_count_06RightLeft eleven_wide_prime_count_06RightRight

theorem eleven_wide_prime_count_06 : (nearElevenWidePrimeRange 163991 27300).length = 2255 :=
  wide_prime_count_join (start := 163991) (left := 14000) (right := 13300)
    (middle := 177991) (length := 27300) (countL := 1146) (countR := 1109)
    (count := 2255) rfl rfl rfl eleven_wide_prime_count_06Left eleven_wide_prime_count_06Right

#print axioms eleven_wide_prime_count_06

end OMA.Erdos1052Z11NearElevenWidePrimeCounts
