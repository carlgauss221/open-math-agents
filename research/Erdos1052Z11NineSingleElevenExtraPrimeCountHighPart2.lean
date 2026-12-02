import Erdos1052Z11NineSingleElevenExtraPrimeRange

namespace OMA.Erdos1052Z11NineSingleElevenExtraPrimeRange

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

private theorem count_90691_91691 : (extraElevenIndexRange 90691 1000).length = 25 := by
  decide +kernel

private theorem count_91691_92691 : (extraElevenIndexRange 91691 1000).length = 29 := by
  decide +kernel

private theorem count_92691_93691 : (extraElevenIndexRange 92691 1000).length = 38 := by
  decide +kernel

private theorem count_93691_94691 : (extraElevenIndexRange 93691 1000).length = 24 := by
  decide +kernel

private theorem count_94691_95691 : (extraElevenIndexRange 94691 1000).length = 27 := by
  decide +kernel

private theorem count_95691_96691 : (extraElevenIndexRange 95691 1000).length = 30 := by
  decide +kernel

private theorem count_96691_97691 : (extraElevenIndexRange 96691 1000).length = 27 := by
  decide +kernel

private theorem count_97691_98691 : (extraElevenIndexRange 97691 1000).length = 22 := by
  decide +kernel

private theorem count_98691_99691 : (extraElevenIndexRange 98691 1000).length = 33 := by
  decide +kernel

private theorem count_99691_100691 : (extraElevenIndexRange 99691 1000).length = 30 := by
  decide +kernel

private theorem count_100691_101691 : (extraElevenIndexRange 100691 1000).length = 19 := by
  decide +kernel

private theorem count_101691_102691 : (extraElevenIndexRange 101691 1000).length = 30 := by
  decide +kernel

private theorem count_102691_103691 : (extraElevenIndexRange 102691 1000).length = 17 := by
  decide +kernel

private theorem count_103691_104691 : (extraElevenIndexRange 103691 1000).length = 30 := by
  decide +kernel

private theorem count_104691_105691 : (extraElevenIndexRange 104691 1000).length = 25 := by
  decide +kernel

private theorem count_91691_93691 : (extraElevenIndexRange 91691 2000).length = 67 :=
  extra_eleven_index_range_length_join (start := 91691)
    (left := 1000) (right := 1000) (middle := 92691)
    (length := 2000) (a := 29) (b := 38) rfl rfl count_91691_92691 count_92691_93691

private theorem count_90691_93691 : (extraElevenIndexRange 90691 3000).length = 92 :=
  extra_eleven_index_range_length_join (start := 90691)
    (left := 1000) (right := 2000) (middle := 91691)
    (length := 3000) (a := 25) (b := 67) rfl rfl count_90691_91691 count_91691_93691

private theorem count_93691_95691 : (extraElevenIndexRange 93691 2000).length = 51 :=
  extra_eleven_index_range_length_join (start := 93691)
    (left := 1000) (right := 1000) (middle := 94691)
    (length := 2000) (a := 24) (b := 27) rfl rfl count_93691_94691 count_94691_95691

private theorem count_95691_97691 : (extraElevenIndexRange 95691 2000).length = 57 :=
  extra_eleven_index_range_length_join (start := 95691)
    (left := 1000) (right := 1000) (middle := 96691)
    (length := 2000) (a := 30) (b := 27) rfl rfl count_95691_96691 count_96691_97691

private theorem count_93691_97691 : (extraElevenIndexRange 93691 4000).length = 108 :=
  extra_eleven_index_range_length_join (start := 93691)
    (left := 2000) (right := 2000) (middle := 95691)
    (length := 4000) (a := 51) (b := 57) rfl rfl count_93691_95691 count_95691_97691

private theorem count_90691_97691 : (extraElevenIndexRange 90691 7000).length = 200 :=
  extra_eleven_index_range_length_join (start := 90691)
    (left := 3000) (right := 4000) (middle := 93691)
    (length := 7000) (a := 92) (b := 108) rfl rfl count_90691_93691 count_93691_97691

private theorem count_97691_99691 : (extraElevenIndexRange 97691 2000).length = 55 :=
  extra_eleven_index_range_length_join (start := 97691)
    (left := 1000) (right := 1000) (middle := 98691)
    (length := 2000) (a := 22) (b := 33) rfl rfl count_97691_98691 count_98691_99691

private theorem count_99691_101691 : (extraElevenIndexRange 99691 2000).length = 49 :=
  extra_eleven_index_range_length_join (start := 99691)
    (left := 1000) (right := 1000) (middle := 100691)
    (length := 2000) (a := 30) (b := 19) rfl rfl count_99691_100691 count_100691_101691

private theorem count_97691_101691 : (extraElevenIndexRange 97691 4000).length = 104 :=
  extra_eleven_index_range_length_join (start := 97691)
    (left := 2000) (right := 2000) (middle := 99691)
    (length := 4000) (a := 55) (b := 49) rfl rfl count_97691_99691 count_99691_101691

private theorem count_101691_103691 : (extraElevenIndexRange 101691 2000).length = 47 :=
  extra_eleven_index_range_length_join (start := 101691)
    (left := 1000) (right := 1000) (middle := 102691)
    (length := 2000) (a := 30) (b := 17) rfl rfl count_101691_102691 count_102691_103691

private theorem count_103691_105691 : (extraElevenIndexRange 103691 2000).length = 55 :=
  extra_eleven_index_range_length_join (start := 103691)
    (left := 1000) (right := 1000) (middle := 104691)
    (length := 2000) (a := 30) (b := 25) rfl rfl count_103691_104691 count_104691_105691

private theorem count_101691_105691 : (extraElevenIndexRange 101691 4000).length = 102 :=
  extra_eleven_index_range_length_join (start := 101691)
    (left := 2000) (right := 2000) (middle := 103691)
    (length := 4000) (a := 47) (b := 55) rfl rfl count_101691_103691 count_103691_105691

private theorem count_97691_105691 : (extraElevenIndexRange 97691 8000).length = 206 :=
  extra_eleven_index_range_length_join (start := 97691)
    (left := 4000) (right := 4000) (middle := 101691)
    (length := 8000) (a := 104) (b := 102) rfl rfl count_97691_101691 count_101691_105691

theorem extra_eleven_middle_length_part2 : (extraElevenIndexRange 90691 15000).length = 406 :=
  extra_eleven_index_range_length_join (start := 90691)
    (left := 7000) (right := 8000) (middle := 97691)
    (length := 15000) (a := 200) (b := 206) rfl rfl count_90691_97691 count_97691_105691

#print axioms extra_eleven_middle_length_part2

end OMA.Erdos1052Z11NineSingleElevenExtraPrimeRange
