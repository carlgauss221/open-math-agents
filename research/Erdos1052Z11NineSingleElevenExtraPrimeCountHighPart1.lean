import Erdos1052Z11NineSingleElevenExtraPrimeRange

namespace OMA.Erdos1052Z11NineSingleElevenExtraPrimeRange

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

private theorem count_75691_76691 : (extraElevenIndexRange 75691 1000).length = 21 := by
  decide +kernel

private theorem count_76691_77691 : (extraElevenIndexRange 76691 1000).length = 29 := by
  decide +kernel

private theorem count_77691_78691 : (extraElevenIndexRange 77691 1000).length = 21 := by
  decide +kernel

private theorem count_78691_79691 : (extraElevenIndexRange 78691 1000).length = 27 := by
  decide +kernel

private theorem count_79691_80691 : (extraElevenIndexRange 79691 1000).length = 18 := by
  decide +kernel

private theorem count_80691_81691 : (extraElevenIndexRange 80691 1000).length = 25 := by
  decide +kernel

private theorem count_81691_82691 : (extraElevenIndexRange 81691 1000).length = 29 := by
  decide +kernel

private theorem count_82691_83691 : (extraElevenIndexRange 82691 1000).length = 30 := by
  decide +kernel

private theorem count_83691_84691 : (extraElevenIndexRange 83691 1000).length = 26 := by
  decide +kernel

private theorem count_84691_85691 : (extraElevenIndexRange 84691 1000).length = 29 := by
  decide +kernel

private theorem count_85691_86691 : (extraElevenIndexRange 85691 1000).length = 33 := by
  decide +kernel

private theorem count_86691_87691 : (extraElevenIndexRange 86691 1000).length = 28 := by
  decide +kernel

private theorem count_87691_88691 : (extraElevenIndexRange 87691 1000).length = 25 := by
  decide +kernel

private theorem count_88691_89691 : (extraElevenIndexRange 88691 1000).length = 26 := by
  decide +kernel

private theorem count_89691_90691 : (extraElevenIndexRange 89691 1000).length = 28 := by
  decide +kernel

private theorem count_76691_78691 : (extraElevenIndexRange 76691 2000).length = 50 :=
  extra_eleven_index_range_length_join (start := 76691)
    (left := 1000) (right := 1000) (middle := 77691)
    (length := 2000) (a := 29) (b := 21) rfl rfl count_76691_77691 count_77691_78691

private theorem count_75691_78691 : (extraElevenIndexRange 75691 3000).length = 71 :=
  extra_eleven_index_range_length_join (start := 75691)
    (left := 1000) (right := 2000) (middle := 76691)
    (length := 3000) (a := 21) (b := 50) rfl rfl count_75691_76691 count_76691_78691

private theorem count_78691_80691 : (extraElevenIndexRange 78691 2000).length = 45 :=
  extra_eleven_index_range_length_join (start := 78691)
    (left := 1000) (right := 1000) (middle := 79691)
    (length := 2000) (a := 27) (b := 18) rfl rfl count_78691_79691 count_79691_80691

private theorem count_80691_82691 : (extraElevenIndexRange 80691 2000).length = 54 :=
  extra_eleven_index_range_length_join (start := 80691)
    (left := 1000) (right := 1000) (middle := 81691)
    (length := 2000) (a := 25) (b := 29) rfl rfl count_80691_81691 count_81691_82691

private theorem count_78691_82691 : (extraElevenIndexRange 78691 4000).length = 99 :=
  extra_eleven_index_range_length_join (start := 78691)
    (left := 2000) (right := 2000) (middle := 80691)
    (length := 4000) (a := 45) (b := 54) rfl rfl count_78691_80691 count_80691_82691

private theorem count_75691_82691 : (extraElevenIndexRange 75691 7000).length = 170 :=
  extra_eleven_index_range_length_join (start := 75691)
    (left := 3000) (right := 4000) (middle := 78691)
    (length := 7000) (a := 71) (b := 99) rfl rfl count_75691_78691 count_78691_82691

private theorem count_82691_84691 : (extraElevenIndexRange 82691 2000).length = 56 :=
  extra_eleven_index_range_length_join (start := 82691)
    (left := 1000) (right := 1000) (middle := 83691)
    (length := 2000) (a := 30) (b := 26) rfl rfl count_82691_83691 count_83691_84691

private theorem count_84691_86691 : (extraElevenIndexRange 84691 2000).length = 62 :=
  extra_eleven_index_range_length_join (start := 84691)
    (left := 1000) (right := 1000) (middle := 85691)
    (length := 2000) (a := 29) (b := 33) rfl rfl count_84691_85691 count_85691_86691

private theorem count_82691_86691 : (extraElevenIndexRange 82691 4000).length = 118 :=
  extra_eleven_index_range_length_join (start := 82691)
    (left := 2000) (right := 2000) (middle := 84691)
    (length := 4000) (a := 56) (b := 62) rfl rfl count_82691_84691 count_84691_86691

private theorem count_86691_88691 : (extraElevenIndexRange 86691 2000).length = 53 :=
  extra_eleven_index_range_length_join (start := 86691)
    (left := 1000) (right := 1000) (middle := 87691)
    (length := 2000) (a := 28) (b := 25) rfl rfl count_86691_87691 count_87691_88691

private theorem count_88691_90691 : (extraElevenIndexRange 88691 2000).length = 54 :=
  extra_eleven_index_range_length_join (start := 88691)
    (left := 1000) (right := 1000) (middle := 89691)
    (length := 2000) (a := 26) (b := 28) rfl rfl count_88691_89691 count_89691_90691

private theorem count_86691_90691 : (extraElevenIndexRange 86691 4000).length = 107 :=
  extra_eleven_index_range_length_join (start := 86691)
    (left := 2000) (right := 2000) (middle := 88691)
    (length := 4000) (a := 53) (b := 54) rfl rfl count_86691_88691 count_88691_90691

private theorem count_82691_90691 : (extraElevenIndexRange 82691 8000).length = 225 :=
  extra_eleven_index_range_length_join (start := 82691)
    (left := 4000) (right := 4000) (middle := 86691)
    (length := 8000) (a := 118) (b := 107) rfl rfl count_82691_86691 count_86691_90691

theorem extra_eleven_middle_length_part1 : (extraElevenIndexRange 75691 15000).length = 395 :=
  extra_eleven_index_range_length_join (start := 75691)
    (left := 7000) (right := 8000) (middle := 82691)
    (length := 15000) (a := 170) (b := 225) rfl rfl count_75691_82691 count_82691_90691

#print axioms extra_eleven_middle_length_part1

end OMA.Erdos1052Z11NineSingleElevenExtraPrimeRange
