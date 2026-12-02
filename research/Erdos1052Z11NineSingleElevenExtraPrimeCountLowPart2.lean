import Erdos1052Z11NineSingleElevenExtraPrimeRange

namespace OMA.Erdos1052Z11NineSingleElevenExtraPrimeRange

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

private theorem block00 : (extraElevenIndexRange 40191 1000).length = 25 := by decide +kernel

private theorem block01 : (extraElevenIndexRange 41191 1000).length = 32 := by decide +kernel

private theorem block02 : (extraElevenIndexRange 42191 1000).length = 32 := by decide +kernel

private theorem block03 : (extraElevenIndexRange 43191 1000).length = 38 := by decide +kernel

private theorem block04 : (extraElevenIndexRange 44191 1000).length = 29 := by decide +kernel

private theorem block05 : (extraElevenIndexRange 45191 1000).length = 33 := by decide +kernel

private theorem block06 : (extraElevenIndexRange 46191 1000).length = 30 := by decide +kernel

private theorem block07 : (extraElevenIndexRange 47191 1000).length = 31 := by decide +kernel

private theorem block08 : (extraElevenIndexRange 48191 1000).length = 32 := by decide +kernel

private theorem block09 : (extraElevenIndexRange 49191 1000).length = 27 := by decide +kernel

private theorem block10 : (extraElevenIndexRange 50191 1000).length = 25 := by decide +kernel

private theorem block11 : (extraElevenIndexRange 51191 1000).length = 31 := by decide +kernel

private theorem block12 : (extraElevenIndexRange 52191 1000).length = 22 := by decide +kernel

private theorem block13 : (extraElevenIndexRange 53191 1000).length = 31 := by decide +kernel

private theorem block14 : (extraElevenIndexRange 54191 1000).length = 30 := by decide +kernel

private theorem block15 : (extraElevenIndexRange 55191 1000).length = 32 := by decide +kernel

private theorem block16 : (extraElevenIndexRange 56191 1000).length = 23 := by decide +kernel

private theorem block17 : (extraElevenIndexRange 57191 1000).length = 29 := by decide +kernel

private theorem block18 : (extraElevenIndexRange 58191 1000).length = 30 := by decide +kernel

private theorem block19 : (extraElevenIndexRange 59191 1000).length = 33 := by decide +kernel

private theorem block20 : (extraElevenIndexRange 60191 500).length = 16 := by decide +kernel

private theorem extra_eleven_low_part_2LeftLeftLeft : (extraElevenIndexRange 40191 2000).length = 57 :=
  extra_eleven_index_range_length_join
    (start := 40191) (left := 1000) (right := 1000) (middle := 41191) (length := 2000)
    (a := 25) (b := 32) rfl rfl block00 block01

private theorem extra_eleven_low_part_2LeftLeftRightRight : (extraElevenIndexRange 43191 2000).length = 67 :=
  extra_eleven_index_range_length_join
    (start := 43191) (left := 1000) (right := 1000) (middle := 44191) (length := 2000)
    (a := 38) (b := 29) rfl rfl block03 block04

private theorem extra_eleven_low_part_2LeftLeftRight : (extraElevenIndexRange 42191 3000).length = 99 :=
  extra_eleven_index_range_length_join
    (start := 42191) (left := 1000) (right := 2000) (middle := 43191) (length := 3000)
    (a := 32) (b := 67) rfl rfl block02 extra_eleven_low_part_2LeftLeftRightRight

private theorem extra_eleven_low_part_2LeftLeft : (extraElevenIndexRange 40191 5000).length = 156 :=
  extra_eleven_index_range_length_join
    (start := 40191) (left := 2000) (right := 3000) (middle := 42191) (length := 5000)
    (a := 57) (b := 99) rfl rfl extra_eleven_low_part_2LeftLeftLeft extra_eleven_low_part_2LeftLeftRight

private theorem extra_eleven_low_part_2LeftRightLeft : (extraElevenIndexRange 45191 2000).length = 63 :=
  extra_eleven_index_range_length_join
    (start := 45191) (left := 1000) (right := 1000) (middle := 46191) (length := 2000)
    (a := 33) (b := 30) rfl rfl block05 block06

private theorem extra_eleven_low_part_2LeftRightRightRight : (extraElevenIndexRange 48191 2000).length = 59 :=
  extra_eleven_index_range_length_join
    (start := 48191) (left := 1000) (right := 1000) (middle := 49191) (length := 2000)
    (a := 32) (b := 27) rfl rfl block08 block09

private theorem extra_eleven_low_part_2LeftRightRight : (extraElevenIndexRange 47191 3000).length = 90 :=
  extra_eleven_index_range_length_join
    (start := 47191) (left := 1000) (right := 2000) (middle := 48191) (length := 3000)
    (a := 31) (b := 59) rfl rfl block07 extra_eleven_low_part_2LeftRightRightRight

private theorem extra_eleven_low_part_2LeftRight : (extraElevenIndexRange 45191 5000).length = 153 :=
  extra_eleven_index_range_length_join
    (start := 45191) (left := 2000) (right := 3000) (middle := 47191) (length := 5000)
    (a := 63) (b := 90) rfl rfl extra_eleven_low_part_2LeftRightLeft extra_eleven_low_part_2LeftRightRight

private theorem extra_eleven_low_part_2Left : (extraElevenIndexRange 40191 10000).length = 309 :=
  extra_eleven_index_range_length_join
    (start := 40191) (left := 5000) (right := 5000) (middle := 45191) (length := 10000)
    (a := 156) (b := 153) rfl rfl extra_eleven_low_part_2LeftLeft extra_eleven_low_part_2LeftRight

private theorem extra_eleven_low_part_2RightLeftLeft : (extraElevenIndexRange 50191 2000).length = 56 :=
  extra_eleven_index_range_length_join
    (start := 50191) (left := 1000) (right := 1000) (middle := 51191) (length := 2000)
    (a := 25) (b := 31) rfl rfl block10 block11

private theorem extra_eleven_low_part_2RightLeftRightRight : (extraElevenIndexRange 53191 2000).length = 61 :=
  extra_eleven_index_range_length_join
    (start := 53191) (left := 1000) (right := 1000) (middle := 54191) (length := 2000)
    (a := 31) (b := 30) rfl rfl block13 block14

private theorem extra_eleven_low_part_2RightLeftRight : (extraElevenIndexRange 52191 3000).length = 83 :=
  extra_eleven_index_range_length_join
    (start := 52191) (left := 1000) (right := 2000) (middle := 53191) (length := 3000)
    (a := 22) (b := 61) rfl rfl block12 extra_eleven_low_part_2RightLeftRightRight

private theorem extra_eleven_low_part_2RightLeft : (extraElevenIndexRange 50191 5000).length = 139 :=
  extra_eleven_index_range_length_join
    (start := 50191) (left := 2000) (right := 3000) (middle := 52191) (length := 5000)
    (a := 56) (b := 83) rfl rfl extra_eleven_low_part_2RightLeftLeft extra_eleven_low_part_2RightLeftRight

private theorem extra_eleven_low_part_2RightRightLeftRight : (extraElevenIndexRange 56191 2000).length = 52 :=
  extra_eleven_index_range_length_join
    (start := 56191) (left := 1000) (right := 1000) (middle := 57191) (length := 2000)
    (a := 23) (b := 29) rfl rfl block16 block17

private theorem extra_eleven_low_part_2RightRightLeft : (extraElevenIndexRange 55191 3000).length = 84 :=
  extra_eleven_index_range_length_join
    (start := 55191) (left := 1000) (right := 2000) (middle := 56191) (length := 3000)
    (a := 32) (b := 52) rfl rfl block15 extra_eleven_low_part_2RightRightLeftRight

private theorem extra_eleven_low_part_2RightRightRightRight : (extraElevenIndexRange 59191 1500).length = 49 :=
  extra_eleven_index_range_length_join
    (start := 59191) (left := 1000) (right := 500) (middle := 60191) (length := 1500)
    (a := 33) (b := 16) rfl rfl block19 block20

private theorem extra_eleven_low_part_2RightRightRight : (extraElevenIndexRange 58191 2500).length = 79 :=
  extra_eleven_index_range_length_join
    (start := 58191) (left := 1000) (right := 1500) (middle := 59191) (length := 2500)
    (a := 30) (b := 49) rfl rfl block18 extra_eleven_low_part_2RightRightRightRight

private theorem extra_eleven_low_part_2RightRight : (extraElevenIndexRange 55191 5500).length = 163 :=
  extra_eleven_index_range_length_join
    (start := 55191) (left := 3000) (right := 2500) (middle := 58191) (length := 5500)
    (a := 84) (b := 79) rfl rfl extra_eleven_low_part_2RightRightLeft extra_eleven_low_part_2RightRightRight

private theorem extra_eleven_low_part_2Right : (extraElevenIndexRange 50191 10500).length = 302 :=
  extra_eleven_index_range_length_join
    (start := 50191) (left := 5000) (right := 5500) (middle := 55191) (length := 10500)
    (a := 139) (b := 163) rfl rfl extra_eleven_low_part_2RightLeft extra_eleven_low_part_2RightRight

theorem extra_eleven_low_part_2 : (extraElevenIndexRange 40191 20500).length = 611 :=
  extra_eleven_index_range_length_join
    (start := 40191) (left := 10000) (right := 10500) (middle := 50191) (length := 20500)
    (a := 309) (b := 302) rfl rfl extra_eleven_low_part_2Left extra_eleven_low_part_2Right

#print axioms extra_eleven_low_part_2

end OMA.Erdos1052Z11NineSingleElevenExtraPrimeRange
