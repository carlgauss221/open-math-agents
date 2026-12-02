import Erdos1052Z11NearElevenWidePrimeCountJoin

namespace OMA.Erdos1052Z11NearElevenWidePrimeCounts

open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck (nearElevenWidePrimeRange)

set_option Elab.async false
set_option maxRecDepth 17000
set_option maxHeartbeats 15000000

private theorem block00 : (nearElevenWidePrimeRange 136691 1000).length = 85 := by
  decide +kernel

private theorem block01 : (nearElevenWidePrimeRange 137691 1000).length = 89 := by
  decide +kernel

private theorem block02 : (nearElevenWidePrimeRange 138691 1000).length = 77 := by
  decide +kernel

private theorem block03 : (nearElevenWidePrimeRange 139691 1000).length = 90 := by
  decide +kernel

private theorem block04 : (nearElevenWidePrimeRange 140691 1000).length = 86 := by
  decide +kernel

private theorem block05 : (nearElevenWidePrimeRange 141691 1000).length = 82 := by
  decide +kernel

private theorem block06 : (nearElevenWidePrimeRange 142691 1000).length = 80 := by
  decide +kernel

private theorem block07 : (nearElevenWidePrimeRange 143691 1000).length = 77 := by
  decide +kernel

private theorem block08 : (nearElevenWidePrimeRange 144691 1000).length = 85 := by
  decide +kernel

private theorem block09 : (nearElevenWidePrimeRange 145691 1000).length = 85 := by
  decide +kernel

private theorem block10 : (nearElevenWidePrimeRange 146691 1000).length = 85 := by
  decide +kernel

private theorem block11 : (nearElevenWidePrimeRange 147691 1000).length = 77 := by
  decide +kernel

private theorem block12 : (nearElevenWidePrimeRange 148691 1000).length = 93 := by
  decide +kernel

private theorem block13 : (nearElevenWidePrimeRange 149691 1000).length = 85 := by
  decide +kernel

private theorem block14 : (nearElevenWidePrimeRange 150691 1000).length = 92 := by
  decide +kernel

private theorem block15 : (nearElevenWidePrimeRange 151691 1000).length = 84 := by
  decide +kernel

private theorem block16 : (nearElevenWidePrimeRange 152691 1000).length = 83 := by
  decide +kernel

private theorem block17 : (nearElevenWidePrimeRange 153691 1000).length = 81 := by
  decide +kernel

private theorem block18 : (nearElevenWidePrimeRange 154691 1000).length = 86 := by
  decide +kernel

private theorem block19 : (nearElevenWidePrimeRange 155691 1000).length = 78 := by
  decide +kernel

private theorem block20 : (nearElevenWidePrimeRange 156691 1000).length = 87 := by
  decide +kernel

private theorem block21 : (nearElevenWidePrimeRange 157691 1000).length = 79 := by
  decide +kernel

private theorem block22 : (nearElevenWidePrimeRange 158691 1000).length = 80 := by
  decide +kernel

private theorem block23 : (nearElevenWidePrimeRange 159691 1000).length = 86 := by
  decide +kernel

private theorem block24 : (nearElevenWidePrimeRange 160691 1000).length = 82 := by
  decide +kernel

private theorem block25 : (nearElevenWidePrimeRange 161691 1000).length = 79 := by
  decide +kernel

private theorem block26 : (nearElevenWidePrimeRange 162691 1000).length = 86 := by
  decide +kernel

private theorem block27 : (nearElevenWidePrimeRange 163691 300).length = 24 := by
  decide +kernel

private theorem eleven_wide_prime_count_05LeftLeftLeftRight : (nearElevenWidePrimeRange 137691 2000).length = 166 :=
  wide_prime_count_join (start := 137691) (left := 1000) (right := 1000)
    (middle := 138691) (length := 2000) (countL := 89) (countR := 77)
    (count := 166) rfl rfl rfl block01 block02

private theorem eleven_wide_prime_count_05LeftLeftLeft : (nearElevenWidePrimeRange 136691 3000).length = 251 :=
  wide_prime_count_join (start := 136691) (left := 1000) (right := 2000)
    (middle := 137691) (length := 3000) (countL := 85) (countR := 166)
    (count := 251) rfl rfl rfl block00 eleven_wide_prime_count_05LeftLeftLeftRight

private theorem eleven_wide_prime_count_05LeftLeftRightLeft : (nearElevenWidePrimeRange 139691 2000).length = 176 :=
  wide_prime_count_join (start := 139691) (left := 1000) (right := 1000)
    (middle := 140691) (length := 2000) (countL := 90) (countR := 86)
    (count := 176) rfl rfl rfl block03 block04

private theorem eleven_wide_prime_count_05LeftLeftRightRight : (nearElevenWidePrimeRange 141691 2000).length = 162 :=
  wide_prime_count_join (start := 141691) (left := 1000) (right := 1000)
    (middle := 142691) (length := 2000) (countL := 82) (countR := 80)
    (count := 162) rfl rfl rfl block05 block06

private theorem eleven_wide_prime_count_05LeftLeftRight : (nearElevenWidePrimeRange 139691 4000).length = 338 :=
  wide_prime_count_join (start := 139691) (left := 2000) (right := 2000)
    (middle := 141691) (length := 4000) (countL := 176) (countR := 162)
    (count := 338) rfl rfl rfl eleven_wide_prime_count_05LeftLeftRightLeft eleven_wide_prime_count_05LeftLeftRightRight

private theorem eleven_wide_prime_count_05LeftLeft : (nearElevenWidePrimeRange 136691 7000).length = 589 :=
  wide_prime_count_join (start := 136691) (left := 3000) (right := 4000)
    (middle := 139691) (length := 7000) (countL := 251) (countR := 338)
    (count := 589) rfl rfl rfl eleven_wide_prime_count_05LeftLeftLeft eleven_wide_prime_count_05LeftLeftRight

private theorem eleven_wide_prime_count_05LeftRightLeftRight : (nearElevenWidePrimeRange 144691 2000).length = 170 :=
  wide_prime_count_join (start := 144691) (left := 1000) (right := 1000)
    (middle := 145691) (length := 2000) (countL := 85) (countR := 85)
    (count := 170) rfl rfl rfl block08 block09

private theorem eleven_wide_prime_count_05LeftRightLeft : (nearElevenWidePrimeRange 143691 3000).length = 247 :=
  wide_prime_count_join (start := 143691) (left := 1000) (right := 2000)
    (middle := 144691) (length := 3000) (countL := 77) (countR := 170)
    (count := 247) rfl rfl rfl block07 eleven_wide_prime_count_05LeftRightLeftRight

private theorem eleven_wide_prime_count_05LeftRightRightLeft : (nearElevenWidePrimeRange 146691 2000).length = 162 :=
  wide_prime_count_join (start := 146691) (left := 1000) (right := 1000)
    (middle := 147691) (length := 2000) (countL := 85) (countR := 77)
    (count := 162) rfl rfl rfl block10 block11

private theorem eleven_wide_prime_count_05LeftRightRightRight : (nearElevenWidePrimeRange 148691 2000).length = 178 :=
  wide_prime_count_join (start := 148691) (left := 1000) (right := 1000)
    (middle := 149691) (length := 2000) (countL := 93) (countR := 85)
    (count := 178) rfl rfl rfl block12 block13

private theorem eleven_wide_prime_count_05LeftRightRight : (nearElevenWidePrimeRange 146691 4000).length = 340 :=
  wide_prime_count_join (start := 146691) (left := 2000) (right := 2000)
    (middle := 148691) (length := 4000) (countL := 162) (countR := 178)
    (count := 340) rfl rfl rfl eleven_wide_prime_count_05LeftRightRightLeft eleven_wide_prime_count_05LeftRightRightRight

private theorem eleven_wide_prime_count_05LeftRight : (nearElevenWidePrimeRange 143691 7000).length = 587 :=
  wide_prime_count_join (start := 143691) (left := 3000) (right := 4000)
    (middle := 146691) (length := 7000) (countL := 247) (countR := 340)
    (count := 587) rfl rfl rfl eleven_wide_prime_count_05LeftRightLeft eleven_wide_prime_count_05LeftRightRight

private theorem eleven_wide_prime_count_05Left : (nearElevenWidePrimeRange 136691 14000).length = 1176 :=
  wide_prime_count_join (start := 136691) (left := 7000) (right := 7000)
    (middle := 143691) (length := 14000) (countL := 589) (countR := 587)
    (count := 1176) rfl rfl rfl eleven_wide_prime_count_05LeftLeft eleven_wide_prime_count_05LeftRight

private theorem eleven_wide_prime_count_05RightLeftLeftRight : (nearElevenWidePrimeRange 151691 2000).length = 167 :=
  wide_prime_count_join (start := 151691) (left := 1000) (right := 1000)
    (middle := 152691) (length := 2000) (countL := 84) (countR := 83)
    (count := 167) rfl rfl rfl block15 block16

private theorem eleven_wide_prime_count_05RightLeftLeft : (nearElevenWidePrimeRange 150691 3000).length = 259 :=
  wide_prime_count_join (start := 150691) (left := 1000) (right := 2000)
    (middle := 151691) (length := 3000) (countL := 92) (countR := 167)
    (count := 259) rfl rfl rfl block14 eleven_wide_prime_count_05RightLeftLeftRight

private theorem eleven_wide_prime_count_05RightLeftRightLeft : (nearElevenWidePrimeRange 153691 2000).length = 167 :=
  wide_prime_count_join (start := 153691) (left := 1000) (right := 1000)
    (middle := 154691) (length := 2000) (countL := 81) (countR := 86)
    (count := 167) rfl rfl rfl block17 block18

private theorem eleven_wide_prime_count_05RightLeftRightRight : (nearElevenWidePrimeRange 155691 2000).length = 165 :=
  wide_prime_count_join (start := 155691) (left := 1000) (right := 1000)
    (middle := 156691) (length := 2000) (countL := 78) (countR := 87)
    (count := 165) rfl rfl rfl block19 block20

private theorem eleven_wide_prime_count_05RightLeftRight : (nearElevenWidePrimeRange 153691 4000).length = 332 :=
  wide_prime_count_join (start := 153691) (left := 2000) (right := 2000)
    (middle := 155691) (length := 4000) (countL := 167) (countR := 165)
    (count := 332) rfl rfl rfl eleven_wide_prime_count_05RightLeftRightLeft eleven_wide_prime_count_05RightLeftRightRight

private theorem eleven_wide_prime_count_05RightLeft : (nearElevenWidePrimeRange 150691 7000).length = 591 :=
  wide_prime_count_join (start := 150691) (left := 3000) (right := 4000)
    (middle := 153691) (length := 7000) (countL := 259) (countR := 332)
    (count := 591) rfl rfl rfl eleven_wide_prime_count_05RightLeftLeft eleven_wide_prime_count_05RightLeftRight

private theorem eleven_wide_prime_count_05RightRightLeftRight : (nearElevenWidePrimeRange 158691 2000).length = 166 :=
  wide_prime_count_join (start := 158691) (left := 1000) (right := 1000)
    (middle := 159691) (length := 2000) (countL := 80) (countR := 86)
    (count := 166) rfl rfl rfl block22 block23

private theorem eleven_wide_prime_count_05RightRightLeft : (nearElevenWidePrimeRange 157691 3000).length = 245 :=
  wide_prime_count_join (start := 157691) (left := 1000) (right := 2000)
    (middle := 158691) (length := 3000) (countL := 79) (countR := 166)
    (count := 245) rfl rfl rfl block21 eleven_wide_prime_count_05RightRightLeftRight

private theorem eleven_wide_prime_count_05RightRightRightLeft : (nearElevenWidePrimeRange 160691 2000).length = 161 :=
  wide_prime_count_join (start := 160691) (left := 1000) (right := 1000)
    (middle := 161691) (length := 2000) (countL := 82) (countR := 79)
    (count := 161) rfl rfl rfl block24 block25

private theorem eleven_wide_prime_count_05RightRightRightRight : (nearElevenWidePrimeRange 162691 1300).length = 110 :=
  wide_prime_count_join (start := 162691) (left := 1000) (right := 300)
    (middle := 163691) (length := 1300) (countL := 86) (countR := 24)
    (count := 110) rfl rfl rfl block26 block27

private theorem eleven_wide_prime_count_05RightRightRight : (nearElevenWidePrimeRange 160691 3300).length = 271 :=
  wide_prime_count_join (start := 160691) (left := 2000) (right := 1300)
    (middle := 162691) (length := 3300) (countL := 161) (countR := 110)
    (count := 271) rfl rfl rfl eleven_wide_prime_count_05RightRightRightLeft eleven_wide_prime_count_05RightRightRightRight

private theorem eleven_wide_prime_count_05RightRight : (nearElevenWidePrimeRange 157691 6300).length = 516 :=
  wide_prime_count_join (start := 157691) (left := 3000) (right := 3300)
    (middle := 160691) (length := 6300) (countL := 245) (countR := 271)
    (count := 516) rfl rfl rfl eleven_wide_prime_count_05RightRightLeft eleven_wide_prime_count_05RightRightRight

private theorem eleven_wide_prime_count_05Right : (nearElevenWidePrimeRange 150691 13300).length = 1107 :=
  wide_prime_count_join (start := 150691) (left := 7000) (right := 6300)
    (middle := 157691) (length := 13300) (countL := 591) (countR := 516)
    (count := 1107) rfl rfl rfl eleven_wide_prime_count_05RightLeft eleven_wide_prime_count_05RightRight

theorem eleven_wide_prime_count_05 : (nearElevenWidePrimeRange 136691 27300).length = 2283 :=
  wide_prime_count_join (start := 136691) (left := 14000) (right := 13300)
    (middle := 150691) (length := 27300) (countL := 1176) (countR := 1107)
    (count := 2283) rfl rfl rfl eleven_wide_prime_count_05Left eleven_wide_prime_count_05Right

#print axioms eleven_wide_prime_count_05

end OMA.Erdos1052Z11NearElevenWidePrimeCounts
