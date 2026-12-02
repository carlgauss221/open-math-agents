import Erdos1052Z11NineSingleElevenExtraPrimeRange

namespace OMA.Erdos1052Z11NineSingleElevenExtraPrimeRange

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

private theorem block00 : (extraElevenIndexRange 20191 1000).length = 28 := by decide +kernel

private theorem block01 : (extraElevenIndexRange 21191 1000).length = 37 := by decide +kernel

private theorem block02 : (extraElevenIndexRange 22191 1000).length = 32 := by decide +kernel

private theorem block03 : (extraElevenIndexRange 23191 1000).length = 30 := by decide +kernel

private theorem block04 : (extraElevenIndexRange 24191 1000).length = 19 := by decide +kernel

private theorem block05 : (extraElevenIndexRange 25191 1000).length = 33 := by decide +kernel

private theorem block06 : (extraElevenIndexRange 26191 1000).length = 24 := by decide +kernel

private theorem block07 : (extraElevenIndexRange 27191 1000).length = 30 := by decide +kernel

private theorem block08 : (extraElevenIndexRange 28191 1000).length = 30 := by decide +kernel

private theorem block09 : (extraElevenIndexRange 29191 1000).length = 34 := by decide +kernel

private theorem block10 : (extraElevenIndexRange 30191 1000).length = 29 := by decide +kernel

private theorem block11 : (extraElevenIndexRange 31191 1000).length = 33 := by decide +kernel

private theorem block12 : (extraElevenIndexRange 32191 1000).length = 40 := by decide +kernel

private theorem block13 : (extraElevenIndexRange 33191 1000).length = 25 := by decide +kernel

private theorem block14 : (extraElevenIndexRange 34191 1000).length = 32 := by decide +kernel

private theorem block15 : (extraElevenIndexRange 35191 1000).length = 31 := by decide +kernel

private theorem block16 : (extraElevenIndexRange 36191 1000).length = 29 := by decide +kernel

private theorem block17 : (extraElevenIndexRange 37191 1000).length = 30 := by decide +kernel

private theorem block18 : (extraElevenIndexRange 38191 1000).length = 31 := by decide +kernel

private theorem block19 : (extraElevenIndexRange 39191 1000).length = 28 := by decide +kernel

private theorem extra_eleven_low_part_1LeftLeftLeft : (extraElevenIndexRange 20191 2000).length = 65 :=
  extra_eleven_index_range_length_join
    (start := 20191) (left := 1000) (right := 1000) (middle := 21191) (length := 2000)
    (a := 28) (b := 37) rfl rfl block00 block01

private theorem extra_eleven_low_part_1LeftLeftRightRight : (extraElevenIndexRange 23191 2000).length = 49 :=
  extra_eleven_index_range_length_join
    (start := 23191) (left := 1000) (right := 1000) (middle := 24191) (length := 2000)
    (a := 30) (b := 19) rfl rfl block03 block04

private theorem extra_eleven_low_part_1LeftLeftRight : (extraElevenIndexRange 22191 3000).length = 81 :=
  extra_eleven_index_range_length_join
    (start := 22191) (left := 1000) (right := 2000) (middle := 23191) (length := 3000)
    (a := 32) (b := 49) rfl rfl block02 extra_eleven_low_part_1LeftLeftRightRight

private theorem extra_eleven_low_part_1LeftLeft : (extraElevenIndexRange 20191 5000).length = 146 :=
  extra_eleven_index_range_length_join
    (start := 20191) (left := 2000) (right := 3000) (middle := 22191) (length := 5000)
    (a := 65) (b := 81) rfl rfl extra_eleven_low_part_1LeftLeftLeft extra_eleven_low_part_1LeftLeftRight

private theorem extra_eleven_low_part_1LeftRightLeft : (extraElevenIndexRange 25191 2000).length = 57 :=
  extra_eleven_index_range_length_join
    (start := 25191) (left := 1000) (right := 1000) (middle := 26191) (length := 2000)
    (a := 33) (b := 24) rfl rfl block05 block06

private theorem extra_eleven_low_part_1LeftRightRightRight : (extraElevenIndexRange 28191 2000).length = 64 :=
  extra_eleven_index_range_length_join
    (start := 28191) (left := 1000) (right := 1000) (middle := 29191) (length := 2000)
    (a := 30) (b := 34) rfl rfl block08 block09

private theorem extra_eleven_low_part_1LeftRightRight : (extraElevenIndexRange 27191 3000).length = 94 :=
  extra_eleven_index_range_length_join
    (start := 27191) (left := 1000) (right := 2000) (middle := 28191) (length := 3000)
    (a := 30) (b := 64) rfl rfl block07 extra_eleven_low_part_1LeftRightRightRight

private theorem extra_eleven_low_part_1LeftRight : (extraElevenIndexRange 25191 5000).length = 151 :=
  extra_eleven_index_range_length_join
    (start := 25191) (left := 2000) (right := 3000) (middle := 27191) (length := 5000)
    (a := 57) (b := 94) rfl rfl extra_eleven_low_part_1LeftRightLeft extra_eleven_low_part_1LeftRightRight

private theorem extra_eleven_low_part_1Left : (extraElevenIndexRange 20191 10000).length = 297 :=
  extra_eleven_index_range_length_join
    (start := 20191) (left := 5000) (right := 5000) (middle := 25191) (length := 10000)
    (a := 146) (b := 151) rfl rfl extra_eleven_low_part_1LeftLeft extra_eleven_low_part_1LeftRight

private theorem extra_eleven_low_part_1RightLeftLeft : (extraElevenIndexRange 30191 2000).length = 62 :=
  extra_eleven_index_range_length_join
    (start := 30191) (left := 1000) (right := 1000) (middle := 31191) (length := 2000)
    (a := 29) (b := 33) rfl rfl block10 block11

private theorem extra_eleven_low_part_1RightLeftRightRight : (extraElevenIndexRange 33191 2000).length = 57 :=
  extra_eleven_index_range_length_join
    (start := 33191) (left := 1000) (right := 1000) (middle := 34191) (length := 2000)
    (a := 25) (b := 32) rfl rfl block13 block14

private theorem extra_eleven_low_part_1RightLeftRight : (extraElevenIndexRange 32191 3000).length = 97 :=
  extra_eleven_index_range_length_join
    (start := 32191) (left := 1000) (right := 2000) (middle := 33191) (length := 3000)
    (a := 40) (b := 57) rfl rfl block12 extra_eleven_low_part_1RightLeftRightRight

private theorem extra_eleven_low_part_1RightLeft : (extraElevenIndexRange 30191 5000).length = 159 :=
  extra_eleven_index_range_length_join
    (start := 30191) (left := 2000) (right := 3000) (middle := 32191) (length := 5000)
    (a := 62) (b := 97) rfl rfl extra_eleven_low_part_1RightLeftLeft extra_eleven_low_part_1RightLeftRight

private theorem extra_eleven_low_part_1RightRightLeft : (extraElevenIndexRange 35191 2000).length = 60 :=
  extra_eleven_index_range_length_join
    (start := 35191) (left := 1000) (right := 1000) (middle := 36191) (length := 2000)
    (a := 31) (b := 29) rfl rfl block15 block16

private theorem extra_eleven_low_part_1RightRightRightRight : (extraElevenIndexRange 38191 2000).length = 59 :=
  extra_eleven_index_range_length_join
    (start := 38191) (left := 1000) (right := 1000) (middle := 39191) (length := 2000)
    (a := 31) (b := 28) rfl rfl block18 block19

private theorem extra_eleven_low_part_1RightRightRight : (extraElevenIndexRange 37191 3000).length = 89 :=
  extra_eleven_index_range_length_join
    (start := 37191) (left := 1000) (right := 2000) (middle := 38191) (length := 3000)
    (a := 30) (b := 59) rfl rfl block17 extra_eleven_low_part_1RightRightRightRight

private theorem extra_eleven_low_part_1RightRight : (extraElevenIndexRange 35191 5000).length = 149 :=
  extra_eleven_index_range_length_join
    (start := 35191) (left := 2000) (right := 3000) (middle := 37191) (length := 5000)
    (a := 60) (b := 89) rfl rfl extra_eleven_low_part_1RightRightLeft extra_eleven_low_part_1RightRightRight

private theorem extra_eleven_low_part_1Right : (extraElevenIndexRange 30191 10000).length = 308 :=
  extra_eleven_index_range_length_join
    (start := 30191) (left := 5000) (right := 5000) (middle := 35191) (length := 10000)
    (a := 159) (b := 149) rfl rfl extra_eleven_low_part_1RightLeft extra_eleven_low_part_1RightRight

theorem extra_eleven_low_part_1 : (extraElevenIndexRange 20191 20000).length = 605 :=
  extra_eleven_index_range_length_join
    (start := 20191) (left := 10000) (right := 10000) (middle := 30191) (length := 20000)
    (a := 297) (b := 308) rfl rfl extra_eleven_low_part_1Left extra_eleven_low_part_1Right

#print axioms extra_eleven_low_part_1

end OMA.Erdos1052Z11NineSingleElevenExtraPrimeRange
