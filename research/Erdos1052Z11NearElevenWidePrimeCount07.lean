import Erdos1052Z11NearElevenWidePrimeCountJoin

namespace OMA.Erdos1052Z11NearElevenWidePrimeCounts

open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck (nearElevenWidePrimeRange)

set_option Elab.async false
set_option maxRecDepth 17000
set_option maxHeartbeats 15000000

private theorem block00 : (nearElevenWidePrimeRange 191291 1000).length = 84 := by
  decide +kernel

private theorem block01 : (nearElevenWidePrimeRange 192291 1000).length = 85 := by
  decide +kernel

private theorem block02 : (nearElevenWidePrimeRange 193291 1000).length = 84 := by
  decide +kernel

private theorem block03 : (nearElevenWidePrimeRange 194291 1000).length = 79 := by
  decide +kernel

private theorem block04 : (nearElevenWidePrimeRange 195291 1000).length = 81 := by
  decide +kernel

private theorem block05 : (nearElevenWidePrimeRange 196291 1000).length = 79 := by
  decide +kernel

private theorem block06 : (nearElevenWidePrimeRange 197291 1000).length = 85 := by
  decide +kernel

private theorem block07 : (nearElevenWidePrimeRange 198291 1000).length = 80 := by
  decide +kernel

private theorem block08 : (nearElevenWidePrimeRange 199291 1000).length = 82 := by
  decide +kernel

private theorem block09 : (nearElevenWidePrimeRange 200291 1000).length = 77 := by
  decide +kernel

private theorem block10 : (nearElevenWidePrimeRange 201291 1000).length = 85 := by
  decide +kernel

private theorem block11 : (nearElevenWidePrimeRange 202291 1000).length = 75 := by
  decide +kernel

private theorem block12 : (nearElevenWidePrimeRange 203291 1000).length = 78 := by
  decide +kernel

private theorem block13 : (nearElevenWidePrimeRange 204291 1000).length = 83 := by
  decide +kernel

private theorem block14 : (nearElevenWidePrimeRange 205291 1000).length = 88 := by
  decide +kernel

private theorem block15 : (nearElevenWidePrimeRange 206291 1000).length = 77 := by
  decide +kernel

private theorem block16 : (nearElevenWidePrimeRange 207291 1000).length = 90 := by
  decide +kernel

private theorem block17 : (nearElevenWidePrimeRange 208291 1000).length = 82 := by
  decide +kernel

private theorem block18 : (nearElevenWidePrimeRange 209291 1000).length = 94 := by
  decide +kernel

private theorem block19 : (nearElevenWidePrimeRange 210291 1000).length = 81 := by
  decide +kernel

private theorem block20 : (nearElevenWidePrimeRange 211291 1000).length = 79 := by
  decide +kernel

private theorem block21 : (nearElevenWidePrimeRange 212291 1000).length = 77 := by
  decide +kernel

private theorem block22 : (nearElevenWidePrimeRange 213291 1000).length = 80 := by
  decide +kernel

private theorem block23 : (nearElevenWidePrimeRange 214291 1000).length = 78 := by
  decide +kernel

private theorem block24 : (nearElevenWidePrimeRange 215291 1000).length = 77 := by
  decide +kernel

private theorem block25 : (nearElevenWidePrimeRange 216291 1000).length = 77 := by
  decide +kernel

private theorem block26 : (nearElevenWidePrimeRange 217291 1000).length = 81 := by
  decide +kernel

private theorem block27 : (nearElevenWidePrimeRange 218291 300).length = 23 := by
  decide +kernel

private theorem eleven_wide_prime_count_07LeftLeftLeftRight : (nearElevenWidePrimeRange 192291 2000).length = 169 :=
  wide_prime_count_join (start := 192291) (left := 1000) (right := 1000)
    (middle := 193291) (length := 2000) (countL := 85) (countR := 84)
    (count := 169) rfl rfl rfl block01 block02

private theorem eleven_wide_prime_count_07LeftLeftLeft : (nearElevenWidePrimeRange 191291 3000).length = 253 :=
  wide_prime_count_join (start := 191291) (left := 1000) (right := 2000)
    (middle := 192291) (length := 3000) (countL := 84) (countR := 169)
    (count := 253) rfl rfl rfl block00 eleven_wide_prime_count_07LeftLeftLeftRight

private theorem eleven_wide_prime_count_07LeftLeftRightLeft : (nearElevenWidePrimeRange 194291 2000).length = 160 :=
  wide_prime_count_join (start := 194291) (left := 1000) (right := 1000)
    (middle := 195291) (length := 2000) (countL := 79) (countR := 81)
    (count := 160) rfl rfl rfl block03 block04

private theorem eleven_wide_prime_count_07LeftLeftRightRight : (nearElevenWidePrimeRange 196291 2000).length = 164 :=
  wide_prime_count_join (start := 196291) (left := 1000) (right := 1000)
    (middle := 197291) (length := 2000) (countL := 79) (countR := 85)
    (count := 164) rfl rfl rfl block05 block06

private theorem eleven_wide_prime_count_07LeftLeftRight : (nearElevenWidePrimeRange 194291 4000).length = 324 :=
  wide_prime_count_join (start := 194291) (left := 2000) (right := 2000)
    (middle := 196291) (length := 4000) (countL := 160) (countR := 164)
    (count := 324) rfl rfl rfl eleven_wide_prime_count_07LeftLeftRightLeft eleven_wide_prime_count_07LeftLeftRightRight

private theorem eleven_wide_prime_count_07LeftLeft : (nearElevenWidePrimeRange 191291 7000).length = 577 :=
  wide_prime_count_join (start := 191291) (left := 3000) (right := 4000)
    (middle := 194291) (length := 7000) (countL := 253) (countR := 324)
    (count := 577) rfl rfl rfl eleven_wide_prime_count_07LeftLeftLeft eleven_wide_prime_count_07LeftLeftRight

private theorem eleven_wide_prime_count_07LeftRightLeftRight : (nearElevenWidePrimeRange 199291 2000).length = 159 :=
  wide_prime_count_join (start := 199291) (left := 1000) (right := 1000)
    (middle := 200291) (length := 2000) (countL := 82) (countR := 77)
    (count := 159) rfl rfl rfl block08 block09

private theorem eleven_wide_prime_count_07LeftRightLeft : (nearElevenWidePrimeRange 198291 3000).length = 239 :=
  wide_prime_count_join (start := 198291) (left := 1000) (right := 2000)
    (middle := 199291) (length := 3000) (countL := 80) (countR := 159)
    (count := 239) rfl rfl rfl block07 eleven_wide_prime_count_07LeftRightLeftRight

private theorem eleven_wide_prime_count_07LeftRightRightLeft : (nearElevenWidePrimeRange 201291 2000).length = 160 :=
  wide_prime_count_join (start := 201291) (left := 1000) (right := 1000)
    (middle := 202291) (length := 2000) (countL := 85) (countR := 75)
    (count := 160) rfl rfl rfl block10 block11

private theorem eleven_wide_prime_count_07LeftRightRightRight : (nearElevenWidePrimeRange 203291 2000).length = 161 :=
  wide_prime_count_join (start := 203291) (left := 1000) (right := 1000)
    (middle := 204291) (length := 2000) (countL := 78) (countR := 83)
    (count := 161) rfl rfl rfl block12 block13

private theorem eleven_wide_prime_count_07LeftRightRight : (nearElevenWidePrimeRange 201291 4000).length = 321 :=
  wide_prime_count_join (start := 201291) (left := 2000) (right := 2000)
    (middle := 203291) (length := 4000) (countL := 160) (countR := 161)
    (count := 321) rfl rfl rfl eleven_wide_prime_count_07LeftRightRightLeft eleven_wide_prime_count_07LeftRightRightRight

private theorem eleven_wide_prime_count_07LeftRight : (nearElevenWidePrimeRange 198291 7000).length = 560 :=
  wide_prime_count_join (start := 198291) (left := 3000) (right := 4000)
    (middle := 201291) (length := 7000) (countL := 239) (countR := 321)
    (count := 560) rfl rfl rfl eleven_wide_prime_count_07LeftRightLeft eleven_wide_prime_count_07LeftRightRight

private theorem eleven_wide_prime_count_07Left : (nearElevenWidePrimeRange 191291 14000).length = 1137 :=
  wide_prime_count_join (start := 191291) (left := 7000) (right := 7000)
    (middle := 198291) (length := 14000) (countL := 577) (countR := 560)
    (count := 1137) rfl rfl rfl eleven_wide_prime_count_07LeftLeft eleven_wide_prime_count_07LeftRight

private theorem eleven_wide_prime_count_07RightLeftLeftRight : (nearElevenWidePrimeRange 206291 2000).length = 167 :=
  wide_prime_count_join (start := 206291) (left := 1000) (right := 1000)
    (middle := 207291) (length := 2000) (countL := 77) (countR := 90)
    (count := 167) rfl rfl rfl block15 block16

private theorem eleven_wide_prime_count_07RightLeftLeft : (nearElevenWidePrimeRange 205291 3000).length = 255 :=
  wide_prime_count_join (start := 205291) (left := 1000) (right := 2000)
    (middle := 206291) (length := 3000) (countL := 88) (countR := 167)
    (count := 255) rfl rfl rfl block14 eleven_wide_prime_count_07RightLeftLeftRight

private theorem eleven_wide_prime_count_07RightLeftRightLeft : (nearElevenWidePrimeRange 208291 2000).length = 176 :=
  wide_prime_count_join (start := 208291) (left := 1000) (right := 1000)
    (middle := 209291) (length := 2000) (countL := 82) (countR := 94)
    (count := 176) rfl rfl rfl block17 block18

private theorem eleven_wide_prime_count_07RightLeftRightRight : (nearElevenWidePrimeRange 210291 2000).length = 160 :=
  wide_prime_count_join (start := 210291) (left := 1000) (right := 1000)
    (middle := 211291) (length := 2000) (countL := 81) (countR := 79)
    (count := 160) rfl rfl rfl block19 block20

private theorem eleven_wide_prime_count_07RightLeftRight : (nearElevenWidePrimeRange 208291 4000).length = 336 :=
  wide_prime_count_join (start := 208291) (left := 2000) (right := 2000)
    (middle := 210291) (length := 4000) (countL := 176) (countR := 160)
    (count := 336) rfl rfl rfl eleven_wide_prime_count_07RightLeftRightLeft eleven_wide_prime_count_07RightLeftRightRight

private theorem eleven_wide_prime_count_07RightLeft : (nearElevenWidePrimeRange 205291 7000).length = 591 :=
  wide_prime_count_join (start := 205291) (left := 3000) (right := 4000)
    (middle := 208291) (length := 7000) (countL := 255) (countR := 336)
    (count := 591) rfl rfl rfl eleven_wide_prime_count_07RightLeftLeft eleven_wide_prime_count_07RightLeftRight

private theorem eleven_wide_prime_count_07RightRightLeftRight : (nearElevenWidePrimeRange 213291 2000).length = 158 :=
  wide_prime_count_join (start := 213291) (left := 1000) (right := 1000)
    (middle := 214291) (length := 2000) (countL := 80) (countR := 78)
    (count := 158) rfl rfl rfl block22 block23

private theorem eleven_wide_prime_count_07RightRightLeft : (nearElevenWidePrimeRange 212291 3000).length = 235 :=
  wide_prime_count_join (start := 212291) (left := 1000) (right := 2000)
    (middle := 213291) (length := 3000) (countL := 77) (countR := 158)
    (count := 235) rfl rfl rfl block21 eleven_wide_prime_count_07RightRightLeftRight

private theorem eleven_wide_prime_count_07RightRightRightLeft : (nearElevenWidePrimeRange 215291 2000).length = 154 :=
  wide_prime_count_join (start := 215291) (left := 1000) (right := 1000)
    (middle := 216291) (length := 2000) (countL := 77) (countR := 77)
    (count := 154) rfl rfl rfl block24 block25

private theorem eleven_wide_prime_count_07RightRightRightRight : (nearElevenWidePrimeRange 217291 1300).length = 104 :=
  wide_prime_count_join (start := 217291) (left := 1000) (right := 300)
    (middle := 218291) (length := 1300) (countL := 81) (countR := 23)
    (count := 104) rfl rfl rfl block26 block27

private theorem eleven_wide_prime_count_07RightRightRight : (nearElevenWidePrimeRange 215291 3300).length = 258 :=
  wide_prime_count_join (start := 215291) (left := 2000) (right := 1300)
    (middle := 217291) (length := 3300) (countL := 154) (countR := 104)
    (count := 258) rfl rfl rfl eleven_wide_prime_count_07RightRightRightLeft eleven_wide_prime_count_07RightRightRightRight

private theorem eleven_wide_prime_count_07RightRight : (nearElevenWidePrimeRange 212291 6300).length = 493 :=
  wide_prime_count_join (start := 212291) (left := 3000) (right := 3300)
    (middle := 215291) (length := 6300) (countL := 235) (countR := 258)
    (count := 493) rfl rfl rfl eleven_wide_prime_count_07RightRightLeft eleven_wide_prime_count_07RightRightRight

private theorem eleven_wide_prime_count_07Right : (nearElevenWidePrimeRange 205291 13300).length = 1084 :=
  wide_prime_count_join (start := 205291) (left := 7000) (right := 6300)
    (middle := 212291) (length := 13300) (countL := 591) (countR := 493)
    (count := 1084) rfl rfl rfl eleven_wide_prime_count_07RightLeft eleven_wide_prime_count_07RightRight

theorem eleven_wide_prime_count_07 : (nearElevenWidePrimeRange 191291 27300).length = 2221 :=
  wide_prime_count_join (start := 191291) (left := 14000) (right := 13300)
    (middle := 205291) (length := 27300) (countL := 1137) (countR := 1084)
    (count := 2221) rfl rfl rfl eleven_wide_prime_count_07Left eleven_wide_prime_count_07Right

#print axioms eleven_wide_prime_count_07

end OMA.Erdos1052Z11NearElevenWidePrimeCounts
