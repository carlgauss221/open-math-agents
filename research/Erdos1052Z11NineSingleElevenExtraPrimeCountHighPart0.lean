import Erdos1052Z11NineSingleElevenExtraPrimeRange

namespace OMA.Erdos1052Z11NineSingleElevenExtraPrimeRange

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

private theorem count_60691_61691 : (extraElevenIndexRange 60691 1000).length = 30 := by
  decide +kernel

private theorem count_61691_62691 : (extraElevenIndexRange 61691 1000).length = 30 := by
  decide +kernel

private theorem count_62691_63691 : (extraElevenIndexRange 62691 1000).length = 33 := by
  decide +kernel

private theorem count_63691_64691 : (extraElevenIndexRange 63691 1000).length = 25 := by
  decide +kernel

private theorem count_64691_65691 : (extraElevenIndexRange 64691 1000).length = 32 := by
  decide +kernel

private theorem count_65691_66691 : (extraElevenIndexRange 65691 1000).length = 27 := by
  decide +kernel

private theorem count_66691_67691 : (extraElevenIndexRange 66691 1000).length = 28 := by
  decide +kernel

private theorem count_67691_68691 : (extraElevenIndexRange 67691 1000).length = 29 := by
  decide +kernel

private theorem count_68691_69691 : (extraElevenIndexRange 68691 1000).length = 27 := by
  decide +kernel

private theorem count_69691_70691 : (extraElevenIndexRange 69691 1000).length = 28 := by
  decide +kernel

private theorem count_70691_71691 : (extraElevenIndexRange 70691 1000).length = 27 := by
  decide +kernel

private theorem count_71691_72691 : (extraElevenIndexRange 71691 1000).length = 30 := by
  decide +kernel

private theorem count_72691_73691 : (extraElevenIndexRange 72691 1000).length = 23 := by
  decide +kernel

private theorem count_73691_74691 : (extraElevenIndexRange 73691 1000).length = 30 := by
  decide +kernel

private theorem count_74691_75691 : (extraElevenIndexRange 74691 1000).length = 30 := by
  decide +kernel

private theorem count_61691_63691 : (extraElevenIndexRange 61691 2000).length = 63 :=
  extra_eleven_index_range_length_join (start := 61691)
    (left := 1000) (right := 1000) (middle := 62691)
    (length := 2000) (a := 30) (b := 33) rfl rfl count_61691_62691 count_62691_63691

private theorem count_60691_63691 : (extraElevenIndexRange 60691 3000).length = 93 :=
  extra_eleven_index_range_length_join (start := 60691)
    (left := 1000) (right := 2000) (middle := 61691)
    (length := 3000) (a := 30) (b := 63) rfl rfl count_60691_61691 count_61691_63691

private theorem count_63691_65691 : (extraElevenIndexRange 63691 2000).length = 57 :=
  extra_eleven_index_range_length_join (start := 63691)
    (left := 1000) (right := 1000) (middle := 64691)
    (length := 2000) (a := 25) (b := 32) rfl rfl count_63691_64691 count_64691_65691

private theorem count_65691_67691 : (extraElevenIndexRange 65691 2000).length = 55 :=
  extra_eleven_index_range_length_join (start := 65691)
    (left := 1000) (right := 1000) (middle := 66691)
    (length := 2000) (a := 27) (b := 28) rfl rfl count_65691_66691 count_66691_67691

private theorem count_63691_67691 : (extraElevenIndexRange 63691 4000).length = 112 :=
  extra_eleven_index_range_length_join (start := 63691)
    (left := 2000) (right := 2000) (middle := 65691)
    (length := 4000) (a := 57) (b := 55) rfl rfl count_63691_65691 count_65691_67691

private theorem count_60691_67691 : (extraElevenIndexRange 60691 7000).length = 205 :=
  extra_eleven_index_range_length_join (start := 60691)
    (left := 3000) (right := 4000) (middle := 63691)
    (length := 7000) (a := 93) (b := 112) rfl rfl count_60691_63691 count_63691_67691

private theorem count_67691_69691 : (extraElevenIndexRange 67691 2000).length = 56 :=
  extra_eleven_index_range_length_join (start := 67691)
    (left := 1000) (right := 1000) (middle := 68691)
    (length := 2000) (a := 29) (b := 27) rfl rfl count_67691_68691 count_68691_69691

private theorem count_69691_71691 : (extraElevenIndexRange 69691 2000).length = 55 :=
  extra_eleven_index_range_length_join (start := 69691)
    (left := 1000) (right := 1000) (middle := 70691)
    (length := 2000) (a := 28) (b := 27) rfl rfl count_69691_70691 count_70691_71691

private theorem count_67691_71691 : (extraElevenIndexRange 67691 4000).length = 111 :=
  extra_eleven_index_range_length_join (start := 67691)
    (left := 2000) (right := 2000) (middle := 69691)
    (length := 4000) (a := 56) (b := 55) rfl rfl count_67691_69691 count_69691_71691

private theorem count_71691_73691 : (extraElevenIndexRange 71691 2000).length = 53 :=
  extra_eleven_index_range_length_join (start := 71691)
    (left := 1000) (right := 1000) (middle := 72691)
    (length := 2000) (a := 30) (b := 23) rfl rfl count_71691_72691 count_72691_73691

private theorem count_73691_75691 : (extraElevenIndexRange 73691 2000).length = 60 :=
  extra_eleven_index_range_length_join (start := 73691)
    (left := 1000) (right := 1000) (middle := 74691)
    (length := 2000) (a := 30) (b := 30) rfl rfl count_73691_74691 count_74691_75691

private theorem count_71691_75691 : (extraElevenIndexRange 71691 4000).length = 113 :=
  extra_eleven_index_range_length_join (start := 71691)
    (left := 2000) (right := 2000) (middle := 73691)
    (length := 4000) (a := 53) (b := 60) rfl rfl count_71691_73691 count_73691_75691

private theorem count_67691_75691 : (extraElevenIndexRange 67691 8000).length = 224 :=
  extra_eleven_index_range_length_join (start := 67691)
    (left := 4000) (right := 4000) (middle := 71691)
    (length := 8000) (a := 111) (b := 113) rfl rfl count_67691_71691 count_71691_75691

theorem extra_eleven_middle_length_part0 : (extraElevenIndexRange 60691 15000).length = 429 :=
  extra_eleven_index_range_length_join (start := 60691)
    (left := 7000) (right := 8000) (middle := 67691)
    (length := 15000) (a := 205) (b := 224) rfl rfl count_60691_67691 count_67691_75691

#print axioms extra_eleven_middle_length_part0

end OMA.Erdos1052Z11NineSingleElevenExtraPrimeRange
