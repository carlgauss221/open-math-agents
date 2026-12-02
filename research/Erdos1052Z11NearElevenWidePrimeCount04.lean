import Erdos1052Z11NearElevenWidePrimeCountJoin

namespace OMA.Erdos1052Z11NearElevenWidePrimeCounts

open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck (nearElevenWidePrimeRange)

set_option Elab.async false
set_option maxRecDepth 17000
set_option maxHeartbeats 15000000

private theorem block00 : (nearElevenWidePrimeRange 109391 1000).length = 80 := by
  decide +kernel

private theorem block01 : (nearElevenWidePrimeRange 110391 1000).length = 87 := by
  decide +kernel

private theorem block02 : (nearElevenWidePrimeRange 111391 1000).length = 91 := by
  decide +kernel

private theorem block03 : (nearElevenWidePrimeRange 112391 1000).length = 87 := by
  decide +kernel

private theorem block04 : (nearElevenWidePrimeRange 113391 1000).length = 78 := by
  decide +kernel

private theorem block05 : (nearElevenWidePrimeRange 114391 1000).length = 84 := by
  decide +kernel

private theorem block06 : (nearElevenWidePrimeRange 115391 1000).length = 89 := by
  decide +kernel

private theorem block07 : (nearElevenWidePrimeRange 116391 1000).length = 84 := by
  decide +kernel

private theorem block08 : (nearElevenWidePrimeRange 117391 1000).length = 85 := by
  decide +kernel

private theorem block09 : (nearElevenWidePrimeRange 118391 1000).length = 83 := by
  decide +kernel

private theorem block10 : (nearElevenWidePrimeRange 119391 1000).length = 85 := by
  decide +kernel

private theorem block11 : (nearElevenWidePrimeRange 120391 1000).length = 93 := by
  decide +kernel

private theorem block12 : (nearElevenWidePrimeRange 121391 1000).length = 87 := by
  decide +kernel

private theorem block13 : (nearElevenWidePrimeRange 122391 1000).length = 81 := by
  decide +kernel

private theorem block14 : (nearElevenWidePrimeRange 123391 1000).length = 91 := by
  decide +kernel

private theorem block15 : (nearElevenWidePrimeRange 124391 1000).length = 84 := by
  decide +kernel

private theorem block16 : (nearElevenWidePrimeRange 125391 1000).length = 85 := by
  decide +kernel

private theorem block17 : (nearElevenWidePrimeRange 126391 1000).length = 79 := by
  decide +kernel

private theorem block18 : (nearElevenWidePrimeRange 127391 1000).length = 87 := by
  decide +kernel

private theorem block19 : (nearElevenWidePrimeRange 128391 1000).length = 89 := by
  decide +kernel

private theorem block20 : (nearElevenWidePrimeRange 129391 1000).length = 86 := by
  decide +kernel

private theorem block21 : (nearElevenWidePrimeRange 130391 1000).length = 81 := by
  decide +kernel

private theorem block22 : (nearElevenWidePrimeRange 131391 1000).length = 84 := by
  decide +kernel

private theorem block23 : (nearElevenWidePrimeRange 132391 1000).length = 90 := by
  decide +kernel

private theorem block24 : (nearElevenWidePrimeRange 133391 1000).length = 83 := by
  decide +kernel

private theorem block25 : (nearElevenWidePrimeRange 134391 1000).length = 78 := by
  decide +kernel

private theorem block26 : (nearElevenWidePrimeRange 135391 1000).length = 90 := by
  decide +kernel

private theorem block27 : (nearElevenWidePrimeRange 136391 300).length = 30 := by
  decide +kernel

private theorem eleven_wide_prime_count_04LeftLeftLeftRight : (nearElevenWidePrimeRange 110391 2000).length = 178 :=
  wide_prime_count_join (start := 110391) (left := 1000) (right := 1000)
    (middle := 111391) (length := 2000) (countL := 87) (countR := 91)
    (count := 178) rfl rfl rfl block01 block02

private theorem eleven_wide_prime_count_04LeftLeftLeft : (nearElevenWidePrimeRange 109391 3000).length = 258 :=
  wide_prime_count_join (start := 109391) (left := 1000) (right := 2000)
    (middle := 110391) (length := 3000) (countL := 80) (countR := 178)
    (count := 258) rfl rfl rfl block00 eleven_wide_prime_count_04LeftLeftLeftRight

private theorem eleven_wide_prime_count_04LeftLeftRightLeft : (nearElevenWidePrimeRange 112391 2000).length = 165 :=
  wide_prime_count_join (start := 112391) (left := 1000) (right := 1000)
    (middle := 113391) (length := 2000) (countL := 87) (countR := 78)
    (count := 165) rfl rfl rfl block03 block04

private theorem eleven_wide_prime_count_04LeftLeftRightRight : (nearElevenWidePrimeRange 114391 2000).length = 173 :=
  wide_prime_count_join (start := 114391) (left := 1000) (right := 1000)
    (middle := 115391) (length := 2000) (countL := 84) (countR := 89)
    (count := 173) rfl rfl rfl block05 block06

private theorem eleven_wide_prime_count_04LeftLeftRight : (nearElevenWidePrimeRange 112391 4000).length = 338 :=
  wide_prime_count_join (start := 112391) (left := 2000) (right := 2000)
    (middle := 114391) (length := 4000) (countL := 165) (countR := 173)
    (count := 338) rfl rfl rfl eleven_wide_prime_count_04LeftLeftRightLeft eleven_wide_prime_count_04LeftLeftRightRight

private theorem eleven_wide_prime_count_04LeftLeft : (nearElevenWidePrimeRange 109391 7000).length = 596 :=
  wide_prime_count_join (start := 109391) (left := 3000) (right := 4000)
    (middle := 112391) (length := 7000) (countL := 258) (countR := 338)
    (count := 596) rfl rfl rfl eleven_wide_prime_count_04LeftLeftLeft eleven_wide_prime_count_04LeftLeftRight

private theorem eleven_wide_prime_count_04LeftRightLeftRight : (nearElevenWidePrimeRange 117391 2000).length = 168 :=
  wide_prime_count_join (start := 117391) (left := 1000) (right := 1000)
    (middle := 118391) (length := 2000) (countL := 85) (countR := 83)
    (count := 168) rfl rfl rfl block08 block09

private theorem eleven_wide_prime_count_04LeftRightLeft : (nearElevenWidePrimeRange 116391 3000).length = 252 :=
  wide_prime_count_join (start := 116391) (left := 1000) (right := 2000)
    (middle := 117391) (length := 3000) (countL := 84) (countR := 168)
    (count := 252) rfl rfl rfl block07 eleven_wide_prime_count_04LeftRightLeftRight

private theorem eleven_wide_prime_count_04LeftRightRightLeft : (nearElevenWidePrimeRange 119391 2000).length = 178 :=
  wide_prime_count_join (start := 119391) (left := 1000) (right := 1000)
    (middle := 120391) (length := 2000) (countL := 85) (countR := 93)
    (count := 178) rfl rfl rfl block10 block11

private theorem eleven_wide_prime_count_04LeftRightRightRight : (nearElevenWidePrimeRange 121391 2000).length = 168 :=
  wide_prime_count_join (start := 121391) (left := 1000) (right := 1000)
    (middle := 122391) (length := 2000) (countL := 87) (countR := 81)
    (count := 168) rfl rfl rfl block12 block13

private theorem eleven_wide_prime_count_04LeftRightRight : (nearElevenWidePrimeRange 119391 4000).length = 346 :=
  wide_prime_count_join (start := 119391) (left := 2000) (right := 2000)
    (middle := 121391) (length := 4000) (countL := 178) (countR := 168)
    (count := 346) rfl rfl rfl eleven_wide_prime_count_04LeftRightRightLeft eleven_wide_prime_count_04LeftRightRightRight

private theorem eleven_wide_prime_count_04LeftRight : (nearElevenWidePrimeRange 116391 7000).length = 598 :=
  wide_prime_count_join (start := 116391) (left := 3000) (right := 4000)
    (middle := 119391) (length := 7000) (countL := 252) (countR := 346)
    (count := 598) rfl rfl rfl eleven_wide_prime_count_04LeftRightLeft eleven_wide_prime_count_04LeftRightRight

private theorem eleven_wide_prime_count_04Left : (nearElevenWidePrimeRange 109391 14000).length = 1194 :=
  wide_prime_count_join (start := 109391) (left := 7000) (right := 7000)
    (middle := 116391) (length := 14000) (countL := 596) (countR := 598)
    (count := 1194) rfl rfl rfl eleven_wide_prime_count_04LeftLeft eleven_wide_prime_count_04LeftRight

private theorem eleven_wide_prime_count_04RightLeftLeftRight : (nearElevenWidePrimeRange 124391 2000).length = 169 :=
  wide_prime_count_join (start := 124391) (left := 1000) (right := 1000)
    (middle := 125391) (length := 2000) (countL := 84) (countR := 85)
    (count := 169) rfl rfl rfl block15 block16

private theorem eleven_wide_prime_count_04RightLeftLeft : (nearElevenWidePrimeRange 123391 3000).length = 260 :=
  wide_prime_count_join (start := 123391) (left := 1000) (right := 2000)
    (middle := 124391) (length := 3000) (countL := 91) (countR := 169)
    (count := 260) rfl rfl rfl block14 eleven_wide_prime_count_04RightLeftLeftRight

private theorem eleven_wide_prime_count_04RightLeftRightLeft : (nearElevenWidePrimeRange 126391 2000).length = 166 :=
  wide_prime_count_join (start := 126391) (left := 1000) (right := 1000)
    (middle := 127391) (length := 2000) (countL := 79) (countR := 87)
    (count := 166) rfl rfl rfl block17 block18

private theorem eleven_wide_prime_count_04RightLeftRightRight : (nearElevenWidePrimeRange 128391 2000).length = 175 :=
  wide_prime_count_join (start := 128391) (left := 1000) (right := 1000)
    (middle := 129391) (length := 2000) (countL := 89) (countR := 86)
    (count := 175) rfl rfl rfl block19 block20

private theorem eleven_wide_prime_count_04RightLeftRight : (nearElevenWidePrimeRange 126391 4000).length = 341 :=
  wide_prime_count_join (start := 126391) (left := 2000) (right := 2000)
    (middle := 128391) (length := 4000) (countL := 166) (countR := 175)
    (count := 341) rfl rfl rfl eleven_wide_prime_count_04RightLeftRightLeft eleven_wide_prime_count_04RightLeftRightRight

private theorem eleven_wide_prime_count_04RightLeft : (nearElevenWidePrimeRange 123391 7000).length = 601 :=
  wide_prime_count_join (start := 123391) (left := 3000) (right := 4000)
    (middle := 126391) (length := 7000) (countL := 260) (countR := 341)
    (count := 601) rfl rfl rfl eleven_wide_prime_count_04RightLeftLeft eleven_wide_prime_count_04RightLeftRight

private theorem eleven_wide_prime_count_04RightRightLeftRight : (nearElevenWidePrimeRange 131391 2000).length = 174 :=
  wide_prime_count_join (start := 131391) (left := 1000) (right := 1000)
    (middle := 132391) (length := 2000) (countL := 84) (countR := 90)
    (count := 174) rfl rfl rfl block22 block23

private theorem eleven_wide_prime_count_04RightRightLeft : (nearElevenWidePrimeRange 130391 3000).length = 255 :=
  wide_prime_count_join (start := 130391) (left := 1000) (right := 2000)
    (middle := 131391) (length := 3000) (countL := 81) (countR := 174)
    (count := 255) rfl rfl rfl block21 eleven_wide_prime_count_04RightRightLeftRight

private theorem eleven_wide_prime_count_04RightRightRightLeft : (nearElevenWidePrimeRange 133391 2000).length = 161 :=
  wide_prime_count_join (start := 133391) (left := 1000) (right := 1000)
    (middle := 134391) (length := 2000) (countL := 83) (countR := 78)
    (count := 161) rfl rfl rfl block24 block25

private theorem eleven_wide_prime_count_04RightRightRightRight : (nearElevenWidePrimeRange 135391 1300).length = 120 :=
  wide_prime_count_join (start := 135391) (left := 1000) (right := 300)
    (middle := 136391) (length := 1300) (countL := 90) (countR := 30)
    (count := 120) rfl rfl rfl block26 block27

private theorem eleven_wide_prime_count_04RightRightRight : (nearElevenWidePrimeRange 133391 3300).length = 281 :=
  wide_prime_count_join (start := 133391) (left := 2000) (right := 1300)
    (middle := 135391) (length := 3300) (countL := 161) (countR := 120)
    (count := 281) rfl rfl rfl eleven_wide_prime_count_04RightRightRightLeft eleven_wide_prime_count_04RightRightRightRight

private theorem eleven_wide_prime_count_04RightRight : (nearElevenWidePrimeRange 130391 6300).length = 536 :=
  wide_prime_count_join (start := 130391) (left := 3000) (right := 3300)
    (middle := 133391) (length := 6300) (countL := 255) (countR := 281)
    (count := 536) rfl rfl rfl eleven_wide_prime_count_04RightRightLeft eleven_wide_prime_count_04RightRightRight

private theorem eleven_wide_prime_count_04Right : (nearElevenWidePrimeRange 123391 13300).length = 1137 :=
  wide_prime_count_join (start := 123391) (left := 7000) (right := 6300)
    (middle := 130391) (length := 13300) (countL := 601) (countR := 536)
    (count := 1137) rfl rfl rfl eleven_wide_prime_count_04RightLeft eleven_wide_prime_count_04RightRight

theorem eleven_wide_prime_count_04 : (nearElevenWidePrimeRange 109391 27300).length = 2331 :=
  wide_prime_count_join (start := 109391) (left := 14000) (right := 13300)
    (middle := 123391) (length := 27300) (countL := 1194) (countR := 1137)
    (count := 2331) rfl rfl rfl eleven_wide_prime_count_04Left eleven_wide_prime_count_04Right

#print axioms eleven_wide_prime_count_04

end OMA.Erdos1052Z11NearElevenWidePrimeCounts
