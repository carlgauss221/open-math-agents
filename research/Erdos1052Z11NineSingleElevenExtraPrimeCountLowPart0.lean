import Erdos1052Z11NineSingleElevenExtraPrimeRange

namespace OMA.Erdos1052Z11NineSingleElevenExtraPrimeRange

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

private theorem block00 : (extraElevenIndexRange 191 1000).length = 43 := by decide +kernel

private theorem block01 : (extraElevenIndexRange 1191 1000).length = 46 := by decide +kernel

private theorem block02 : (extraElevenIndexRange 2191 1000).length = 37 := by decide +kernel

private theorem block03 : (extraElevenIndexRange 3191 1000).length = 50 := by decide +kernel

private theorem block04 : (extraElevenIndexRange 4191 1000).length = 33 := by decide +kernel

private theorem block05 : (extraElevenIndexRange 5191 1000).length = 35 := by decide +kernel

private theorem block06 : (extraElevenIndexRange 6191 1000).length = 37 := by decide +kernel

private theorem block07 : (extraElevenIndexRange 7191 1000).length = 39 := by decide +kernel

private theorem block08 : (extraElevenIndexRange 8191 1000).length = 32 := by decide +kernel

private theorem block09 : (extraElevenIndexRange 9191 1000).length = 43 := by decide +kernel

private theorem block10 : (extraElevenIndexRange 10191 1000).length = 40 := by decide +kernel

private theorem block11 : (extraElevenIndexRange 11191 1000).length = 31 := by decide +kernel

private theorem block12 : (extraElevenIndexRange 12191 1000).length = 33 := by decide +kernel

private theorem block13 : (extraElevenIndexRange 13191 1000).length = 26 := by decide +kernel

private theorem block14 : (extraElevenIndexRange 14191 1000).length = 25 := by decide +kernel

private theorem block15 : (extraElevenIndexRange 15191 1000).length = 33 := by decide +kernel

private theorem block16 : (extraElevenIndexRange 16191 1000).length = 41 := by decide +kernel

private theorem block17 : (extraElevenIndexRange 17191 1000).length = 37 := by decide +kernel

private theorem block18 : (extraElevenIndexRange 18191 1000).length = 27 := by decide +kernel

private theorem block19 : (extraElevenIndexRange 19191 1000).length = 38 := by decide +kernel

private theorem extra_eleven_low_part_0LeftLeftLeft : (extraElevenIndexRange 191 2000).length = 89 :=
  extra_eleven_index_range_length_join
    (start := 191) (left := 1000) (right := 1000) (middle := 1191) (length := 2000)
    (a := 43) (b := 46) rfl rfl block00 block01

private theorem extra_eleven_low_part_0LeftLeftRightRight : (extraElevenIndexRange 3191 2000).length = 83 :=
  extra_eleven_index_range_length_join
    (start := 3191) (left := 1000) (right := 1000) (middle := 4191) (length := 2000)
    (a := 50) (b := 33) rfl rfl block03 block04

private theorem extra_eleven_low_part_0LeftLeftRight : (extraElevenIndexRange 2191 3000).length = 120 :=
  extra_eleven_index_range_length_join
    (start := 2191) (left := 1000) (right := 2000) (middle := 3191) (length := 3000)
    (a := 37) (b := 83) rfl rfl block02 extra_eleven_low_part_0LeftLeftRightRight

private theorem extra_eleven_low_part_0LeftLeft : (extraElevenIndexRange 191 5000).length = 209 :=
  extra_eleven_index_range_length_join
    (start := 191) (left := 2000) (right := 3000) (middle := 2191) (length := 5000)
    (a := 89) (b := 120) rfl rfl extra_eleven_low_part_0LeftLeftLeft extra_eleven_low_part_0LeftLeftRight

private theorem extra_eleven_low_part_0LeftRightLeft : (extraElevenIndexRange 5191 2000).length = 72 :=
  extra_eleven_index_range_length_join
    (start := 5191) (left := 1000) (right := 1000) (middle := 6191) (length := 2000)
    (a := 35) (b := 37) rfl rfl block05 block06

private theorem extra_eleven_low_part_0LeftRightRightRight : (extraElevenIndexRange 8191 2000).length = 75 :=
  extra_eleven_index_range_length_join
    (start := 8191) (left := 1000) (right := 1000) (middle := 9191) (length := 2000)
    (a := 32) (b := 43) rfl rfl block08 block09

private theorem extra_eleven_low_part_0LeftRightRight : (extraElevenIndexRange 7191 3000).length = 114 :=
  extra_eleven_index_range_length_join
    (start := 7191) (left := 1000) (right := 2000) (middle := 8191) (length := 3000)
    (a := 39) (b := 75) rfl rfl block07 extra_eleven_low_part_0LeftRightRightRight

private theorem extra_eleven_low_part_0LeftRight : (extraElevenIndexRange 5191 5000).length = 186 :=
  extra_eleven_index_range_length_join
    (start := 5191) (left := 2000) (right := 3000) (middle := 7191) (length := 5000)
    (a := 72) (b := 114) rfl rfl extra_eleven_low_part_0LeftRightLeft extra_eleven_low_part_0LeftRightRight

private theorem extra_eleven_low_part_0Left : (extraElevenIndexRange 191 10000).length = 395 :=
  extra_eleven_index_range_length_join
    (start := 191) (left := 5000) (right := 5000) (middle := 5191) (length := 10000)
    (a := 209) (b := 186) rfl rfl extra_eleven_low_part_0LeftLeft extra_eleven_low_part_0LeftRight

private theorem extra_eleven_low_part_0RightLeftLeft : (extraElevenIndexRange 10191 2000).length = 71 :=
  extra_eleven_index_range_length_join
    (start := 10191) (left := 1000) (right := 1000) (middle := 11191) (length := 2000)
    (a := 40) (b := 31) rfl rfl block10 block11

private theorem extra_eleven_low_part_0RightLeftRightRight : (extraElevenIndexRange 13191 2000).length = 51 :=
  extra_eleven_index_range_length_join
    (start := 13191) (left := 1000) (right := 1000) (middle := 14191) (length := 2000)
    (a := 26) (b := 25) rfl rfl block13 block14

private theorem extra_eleven_low_part_0RightLeftRight : (extraElevenIndexRange 12191 3000).length = 84 :=
  extra_eleven_index_range_length_join
    (start := 12191) (left := 1000) (right := 2000) (middle := 13191) (length := 3000)
    (a := 33) (b := 51) rfl rfl block12 extra_eleven_low_part_0RightLeftRightRight

private theorem extra_eleven_low_part_0RightLeft : (extraElevenIndexRange 10191 5000).length = 155 :=
  extra_eleven_index_range_length_join
    (start := 10191) (left := 2000) (right := 3000) (middle := 12191) (length := 5000)
    (a := 71) (b := 84) rfl rfl extra_eleven_low_part_0RightLeftLeft extra_eleven_low_part_0RightLeftRight

private theorem extra_eleven_low_part_0RightRightLeft : (extraElevenIndexRange 15191 2000).length = 74 :=
  extra_eleven_index_range_length_join
    (start := 15191) (left := 1000) (right := 1000) (middle := 16191) (length := 2000)
    (a := 33) (b := 41) rfl rfl block15 block16

private theorem extra_eleven_low_part_0RightRightRightRight : (extraElevenIndexRange 18191 2000).length = 65 :=
  extra_eleven_index_range_length_join
    (start := 18191) (left := 1000) (right := 1000) (middle := 19191) (length := 2000)
    (a := 27) (b := 38) rfl rfl block18 block19

private theorem extra_eleven_low_part_0RightRightRight : (extraElevenIndexRange 17191 3000).length = 102 :=
  extra_eleven_index_range_length_join
    (start := 17191) (left := 1000) (right := 2000) (middle := 18191) (length := 3000)
    (a := 37) (b := 65) rfl rfl block17 extra_eleven_low_part_0RightRightRightRight

private theorem extra_eleven_low_part_0RightRight : (extraElevenIndexRange 15191 5000).length = 176 :=
  extra_eleven_index_range_length_join
    (start := 15191) (left := 2000) (right := 3000) (middle := 17191) (length := 5000)
    (a := 74) (b := 102) rfl rfl extra_eleven_low_part_0RightRightLeft extra_eleven_low_part_0RightRightRight

private theorem extra_eleven_low_part_0Right : (extraElevenIndexRange 10191 10000).length = 331 :=
  extra_eleven_index_range_length_join
    (start := 10191) (left := 5000) (right := 5000) (middle := 15191) (length := 10000)
    (a := 155) (b := 176) rfl rfl extra_eleven_low_part_0RightLeft extra_eleven_low_part_0RightRight

theorem extra_eleven_low_part_0 : (extraElevenIndexRange 191 20000).length = 726 :=
  extra_eleven_index_range_length_join
    (start := 191) (left := 10000) (right := 10000) (middle := 10191) (length := 20000)
    (a := 395) (b := 331) rfl rfl extra_eleven_low_part_0Left extra_eleven_low_part_0Right

#print axioms extra_eleven_low_part_0

end OMA.Erdos1052Z11NineSingleElevenExtraPrimeRange
