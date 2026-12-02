import Erdos1052Z11NearElevenWidePrimeCountJoin

namespace OMA.Erdos1052Z11NearElevenWidePrimeCounts

open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck (nearElevenWidePrimeRange)

set_option Elab.async false
set_option maxRecDepth 17000
set_option maxHeartbeats 15000000

private theorem block00 : (nearElevenWidePrimeRange 218591 1000).length = 85 := by
  decide +kernel

private theorem block01 : (nearElevenWidePrimeRange 219591 1000).length = 89 := by
  decide +kernel

private theorem block02 : (nearElevenWidePrimeRange 220591 1000).length = 80 := by
  decide +kernel

private theorem block03 : (nearElevenWidePrimeRange 221591 1000).length = 81 := by
  decide +kernel

private theorem block04 : (nearElevenWidePrimeRange 222591 1000).length = 86 := by
  decide +kernel

private theorem block05 : (nearElevenWidePrimeRange 223591 1000).length = 76 := by
  decide +kernel

private theorem block06 : (nearElevenWidePrimeRange 224591 1000).length = 84 := by
  decide +kernel

private theorem block07 : (nearElevenWidePrimeRange 225591 1000).length = 78 := by
  decide +kernel

private theorem block08 : (nearElevenWidePrimeRange 226591 1000).length = 83 := by
  decide +kernel

private theorem block09 : (nearElevenWidePrimeRange 227591 1000).length = 80 := by
  decide +kernel

private theorem block10 : (nearElevenWidePrimeRange 228591 1000).length = 87 := by
  decide +kernel

private theorem block11 : (nearElevenWidePrimeRange 229591 1000).length = 91 := by
  decide +kernel

private theorem block12 : (nearElevenWidePrimeRange 230591 1000).length = 80 := by
  decide +kernel

private theorem block13 : (nearElevenWidePrimeRange 231591 1000).length = 73 := by
  decide +kernel

private theorem block14 : (nearElevenWidePrimeRange 232591 1000).length = 73 := by
  decide +kernel

private theorem block15 : (nearElevenWidePrimeRange 233591 1000).length = 82 := by
  decide +kernel

private theorem block16 : (nearElevenWidePrimeRange 234591 1000).length = 79 := by
  decide +kernel

private theorem block17 : (nearElevenWidePrimeRange 235591 1000).length = 73 := by
  decide +kernel

private theorem block18 : (nearElevenWidePrimeRange 236591 1000).length = 75 := by
  decide +kernel

private theorem block19 : (nearElevenWidePrimeRange 237591 1000).length = 84 := by
  decide +kernel

private theorem block20 : (nearElevenWidePrimeRange 238591 1000).length = 81 := by
  decide +kernel

private theorem block21 : (nearElevenWidePrimeRange 239591 1000).length = 79 := by
  decide +kernel

private theorem block22 : (nearElevenWidePrimeRange 240591 1000).length = 84 := by
  decide +kernel

private theorem block23 : (nearElevenWidePrimeRange 241591 1000).length = 83 := by
  decide +kernel

private theorem block24 : (nearElevenWidePrimeRange 242591 1000).length = 81 := by
  decide +kernel

private theorem block25 : (nearElevenWidePrimeRange 243591 1000).length = 83 := by
  decide +kernel

private theorem block26 : (nearElevenWidePrimeRange 244591 1000).length = 79 := by
  decide +kernel

private theorem block27 : (nearElevenWidePrimeRange 245591 227).length = 20 := by
  decide +kernel

private theorem eleven_wide_prime_count_08LeftLeftLeftRight : (nearElevenWidePrimeRange 219591 2000).length = 169 :=
  wide_prime_count_join (start := 219591) (left := 1000) (right := 1000)
    (middle := 220591) (length := 2000) (countL := 89) (countR := 80)
    (count := 169) rfl rfl rfl block01 block02

private theorem eleven_wide_prime_count_08LeftLeftLeft : (nearElevenWidePrimeRange 218591 3000).length = 254 :=
  wide_prime_count_join (start := 218591) (left := 1000) (right := 2000)
    (middle := 219591) (length := 3000) (countL := 85) (countR := 169)
    (count := 254) rfl rfl rfl block00 eleven_wide_prime_count_08LeftLeftLeftRight

private theorem eleven_wide_prime_count_08LeftLeftRightLeft : (nearElevenWidePrimeRange 221591 2000).length = 167 :=
  wide_prime_count_join (start := 221591) (left := 1000) (right := 1000)
    (middle := 222591) (length := 2000) (countL := 81) (countR := 86)
    (count := 167) rfl rfl rfl block03 block04

private theorem eleven_wide_prime_count_08LeftLeftRightRight : (nearElevenWidePrimeRange 223591 2000).length = 160 :=
  wide_prime_count_join (start := 223591) (left := 1000) (right := 1000)
    (middle := 224591) (length := 2000) (countL := 76) (countR := 84)
    (count := 160) rfl rfl rfl block05 block06

private theorem eleven_wide_prime_count_08LeftLeftRight : (nearElevenWidePrimeRange 221591 4000).length = 327 :=
  wide_prime_count_join (start := 221591) (left := 2000) (right := 2000)
    (middle := 223591) (length := 4000) (countL := 167) (countR := 160)
    (count := 327) rfl rfl rfl eleven_wide_prime_count_08LeftLeftRightLeft eleven_wide_prime_count_08LeftLeftRightRight

private theorem eleven_wide_prime_count_08LeftLeft : (nearElevenWidePrimeRange 218591 7000).length = 581 :=
  wide_prime_count_join (start := 218591) (left := 3000) (right := 4000)
    (middle := 221591) (length := 7000) (countL := 254) (countR := 327)
    (count := 581) rfl rfl rfl eleven_wide_prime_count_08LeftLeftLeft eleven_wide_prime_count_08LeftLeftRight

private theorem eleven_wide_prime_count_08LeftRightLeftRight : (nearElevenWidePrimeRange 226591 2000).length = 163 :=
  wide_prime_count_join (start := 226591) (left := 1000) (right := 1000)
    (middle := 227591) (length := 2000) (countL := 83) (countR := 80)
    (count := 163) rfl rfl rfl block08 block09

private theorem eleven_wide_prime_count_08LeftRightLeft : (nearElevenWidePrimeRange 225591 3000).length = 241 :=
  wide_prime_count_join (start := 225591) (left := 1000) (right := 2000)
    (middle := 226591) (length := 3000) (countL := 78) (countR := 163)
    (count := 241) rfl rfl rfl block07 eleven_wide_prime_count_08LeftRightLeftRight

private theorem eleven_wide_prime_count_08LeftRightRightLeft : (nearElevenWidePrimeRange 228591 2000).length = 178 :=
  wide_prime_count_join (start := 228591) (left := 1000) (right := 1000)
    (middle := 229591) (length := 2000) (countL := 87) (countR := 91)
    (count := 178) rfl rfl rfl block10 block11

private theorem eleven_wide_prime_count_08LeftRightRightRight : (nearElevenWidePrimeRange 230591 2000).length = 153 :=
  wide_prime_count_join (start := 230591) (left := 1000) (right := 1000)
    (middle := 231591) (length := 2000) (countL := 80) (countR := 73)
    (count := 153) rfl rfl rfl block12 block13

private theorem eleven_wide_prime_count_08LeftRightRight : (nearElevenWidePrimeRange 228591 4000).length = 331 :=
  wide_prime_count_join (start := 228591) (left := 2000) (right := 2000)
    (middle := 230591) (length := 4000) (countL := 178) (countR := 153)
    (count := 331) rfl rfl rfl eleven_wide_prime_count_08LeftRightRightLeft eleven_wide_prime_count_08LeftRightRightRight

private theorem eleven_wide_prime_count_08LeftRight : (nearElevenWidePrimeRange 225591 7000).length = 572 :=
  wide_prime_count_join (start := 225591) (left := 3000) (right := 4000)
    (middle := 228591) (length := 7000) (countL := 241) (countR := 331)
    (count := 572) rfl rfl rfl eleven_wide_prime_count_08LeftRightLeft eleven_wide_prime_count_08LeftRightRight

private theorem eleven_wide_prime_count_08Left : (nearElevenWidePrimeRange 218591 14000).length = 1153 :=
  wide_prime_count_join (start := 218591) (left := 7000) (right := 7000)
    (middle := 225591) (length := 14000) (countL := 581) (countR := 572)
    (count := 1153) rfl rfl rfl eleven_wide_prime_count_08LeftLeft eleven_wide_prime_count_08LeftRight

private theorem eleven_wide_prime_count_08RightLeftLeftRight : (nearElevenWidePrimeRange 233591 2000).length = 161 :=
  wide_prime_count_join (start := 233591) (left := 1000) (right := 1000)
    (middle := 234591) (length := 2000) (countL := 82) (countR := 79)
    (count := 161) rfl rfl rfl block15 block16

private theorem eleven_wide_prime_count_08RightLeftLeft : (nearElevenWidePrimeRange 232591 3000).length = 234 :=
  wide_prime_count_join (start := 232591) (left := 1000) (right := 2000)
    (middle := 233591) (length := 3000) (countL := 73) (countR := 161)
    (count := 234) rfl rfl rfl block14 eleven_wide_prime_count_08RightLeftLeftRight

private theorem eleven_wide_prime_count_08RightLeftRightLeft : (nearElevenWidePrimeRange 235591 2000).length = 148 :=
  wide_prime_count_join (start := 235591) (left := 1000) (right := 1000)
    (middle := 236591) (length := 2000) (countL := 73) (countR := 75)
    (count := 148) rfl rfl rfl block17 block18

private theorem eleven_wide_prime_count_08RightLeftRightRight : (nearElevenWidePrimeRange 237591 2000).length = 165 :=
  wide_prime_count_join (start := 237591) (left := 1000) (right := 1000)
    (middle := 238591) (length := 2000) (countL := 84) (countR := 81)
    (count := 165) rfl rfl rfl block19 block20

private theorem eleven_wide_prime_count_08RightLeftRight : (nearElevenWidePrimeRange 235591 4000).length = 313 :=
  wide_prime_count_join (start := 235591) (left := 2000) (right := 2000)
    (middle := 237591) (length := 4000) (countL := 148) (countR := 165)
    (count := 313) rfl rfl rfl eleven_wide_prime_count_08RightLeftRightLeft eleven_wide_prime_count_08RightLeftRightRight

private theorem eleven_wide_prime_count_08RightLeft : (nearElevenWidePrimeRange 232591 7000).length = 547 :=
  wide_prime_count_join (start := 232591) (left := 3000) (right := 4000)
    (middle := 235591) (length := 7000) (countL := 234) (countR := 313)
    (count := 547) rfl rfl rfl eleven_wide_prime_count_08RightLeftLeft eleven_wide_prime_count_08RightLeftRight

private theorem eleven_wide_prime_count_08RightRightLeftRight : (nearElevenWidePrimeRange 240591 2000).length = 167 :=
  wide_prime_count_join (start := 240591) (left := 1000) (right := 1000)
    (middle := 241591) (length := 2000) (countL := 84) (countR := 83)
    (count := 167) rfl rfl rfl block22 block23

private theorem eleven_wide_prime_count_08RightRightLeft : (nearElevenWidePrimeRange 239591 3000).length = 246 :=
  wide_prime_count_join (start := 239591) (left := 1000) (right := 2000)
    (middle := 240591) (length := 3000) (countL := 79) (countR := 167)
    (count := 246) rfl rfl rfl block21 eleven_wide_prime_count_08RightRightLeftRight

private theorem eleven_wide_prime_count_08RightRightRightLeft : (nearElevenWidePrimeRange 242591 2000).length = 164 :=
  wide_prime_count_join (start := 242591) (left := 1000) (right := 1000)
    (middle := 243591) (length := 2000) (countL := 81) (countR := 83)
    (count := 164) rfl rfl rfl block24 block25

private theorem eleven_wide_prime_count_08RightRightRightRight : (nearElevenWidePrimeRange 244591 1227).length = 99 :=
  wide_prime_count_join (start := 244591) (left := 1000) (right := 227)
    (middle := 245591) (length := 1227) (countL := 79) (countR := 20)
    (count := 99) rfl rfl rfl block26 block27

private theorem eleven_wide_prime_count_08RightRightRight : (nearElevenWidePrimeRange 242591 3227).length = 263 :=
  wide_prime_count_join (start := 242591) (left := 2000) (right := 1227)
    (middle := 244591) (length := 3227) (countL := 164) (countR := 99)
    (count := 263) rfl rfl rfl eleven_wide_prime_count_08RightRightRightLeft eleven_wide_prime_count_08RightRightRightRight

private theorem eleven_wide_prime_count_08RightRight : (nearElevenWidePrimeRange 239591 6227).length = 509 :=
  wide_prime_count_join (start := 239591) (left := 3000) (right := 3227)
    (middle := 242591) (length := 6227) (countL := 246) (countR := 263)
    (count := 509) rfl rfl rfl eleven_wide_prime_count_08RightRightLeft eleven_wide_prime_count_08RightRightRight

private theorem eleven_wide_prime_count_08Right : (nearElevenWidePrimeRange 232591 13227).length = 1056 :=
  wide_prime_count_join (start := 232591) (left := 7000) (right := 6227)
    (middle := 239591) (length := 13227) (countL := 547) (countR := 509)
    (count := 1056) rfl rfl rfl eleven_wide_prime_count_08RightLeft eleven_wide_prime_count_08RightRight

theorem eleven_wide_prime_count_08 : (nearElevenWidePrimeRange 218591 27227).length = 2209 :=
  wide_prime_count_join (start := 218591) (left := 14000) (right := 13227)
    (middle := 232591) (length := 27227) (countL := 1153) (countR := 1056)
    (count := 2209) rfl rfl rfl eleven_wide_prime_count_08Left eleven_wide_prime_count_08Right

#print axioms eleven_wide_prime_count_08

end OMA.Erdos1052Z11NearElevenWidePrimeCounts
