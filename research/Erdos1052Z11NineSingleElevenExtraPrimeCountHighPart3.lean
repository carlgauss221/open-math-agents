import Erdos1052Z11NineSingleElevenExtraPrimeRange

namespace OMA.Erdos1052Z11NineSingleElevenExtraPrimeRange

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

private theorem count_105691_106691 : (extraElevenIndexRange 105691 1000).length = 21 := by
  decide +kernel

private theorem count_106691_107691 : (extraElevenIndexRange 106691 1000).length = 26 := by
  decide +kernel

private theorem count_107691_108691 : (extraElevenIndexRange 107691 1000).length = 28 := by
  decide +kernel

private theorem count_108691_109691 : (extraElevenIndexRange 108691 1000).length = 23 := by
  decide +kernel

private theorem count_109691_110691 : (extraElevenIndexRange 109691 1000).length = 26 := by
  decide +kernel

private theorem count_110691_111691 : (extraElevenIndexRange 110691 1000).length = 25 := by
  decide +kernel

private theorem count_111691_112691 : (extraElevenIndexRange 111691 1000).length = 25 := by
  decide +kernel

private theorem count_112691_113691 : (extraElevenIndexRange 112691 1000).length = 31 := by
  decide +kernel

private theorem count_113691_114691 : (extraElevenIndexRange 113691 1000).length = 24 := by
  decide +kernel

private theorem count_114691_115691 : (extraElevenIndexRange 114691 1000).length = 21 := by
  decide +kernel

private theorem count_115691_116691 : (extraElevenIndexRange 115691 1000).length = 33 := by
  decide +kernel

private theorem count_116691_117691 : (extraElevenIndexRange 116691 1000).length = 26 := by
  decide +kernel

private theorem count_117691_118691 : (extraElevenIndexRange 117691 1000).length = 30 := by
  decide +kernel

private theorem count_118691_119691 : (extraElevenIndexRange 118691 1000).length = 22 := by
  decide +kernel

private theorem count_119691_120691 : (extraElevenIndexRange 119691 1000).length = 24 := by
  decide +kernel

private theorem count_120691_121238 : (extraElevenIndexRange 120691 547).length = 23 := by
  decide +kernel

private theorem count_105691_107691 : (extraElevenIndexRange 105691 2000).length = 47 :=
  extra_eleven_index_range_length_join (start := 105691)
    (left := 1000) (right := 1000) (middle := 106691)
    (length := 2000) (a := 21) (b := 26) rfl rfl count_105691_106691 count_106691_107691

private theorem count_107691_109691 : (extraElevenIndexRange 107691 2000).length = 51 :=
  extra_eleven_index_range_length_join (start := 107691)
    (left := 1000) (right := 1000) (middle := 108691)
    (length := 2000) (a := 28) (b := 23) rfl rfl count_107691_108691 count_108691_109691

private theorem count_105691_109691 : (extraElevenIndexRange 105691 4000).length = 98 :=
  extra_eleven_index_range_length_join (start := 105691)
    (left := 2000) (right := 2000) (middle := 107691)
    (length := 4000) (a := 47) (b := 51) rfl rfl count_105691_107691 count_107691_109691

private theorem count_109691_111691 : (extraElevenIndexRange 109691 2000).length = 51 :=
  extra_eleven_index_range_length_join (start := 109691)
    (left := 1000) (right := 1000) (middle := 110691)
    (length := 2000) (a := 26) (b := 25) rfl rfl count_109691_110691 count_110691_111691

private theorem count_111691_113691 : (extraElevenIndexRange 111691 2000).length = 56 :=
  extra_eleven_index_range_length_join (start := 111691)
    (left := 1000) (right := 1000) (middle := 112691)
    (length := 2000) (a := 25) (b := 31) rfl rfl count_111691_112691 count_112691_113691

private theorem count_109691_113691 : (extraElevenIndexRange 109691 4000).length = 107 :=
  extra_eleven_index_range_length_join (start := 109691)
    (left := 2000) (right := 2000) (middle := 111691)
    (length := 4000) (a := 51) (b := 56) rfl rfl count_109691_111691 count_111691_113691

private theorem count_105691_113691 : (extraElevenIndexRange 105691 8000).length = 205 :=
  extra_eleven_index_range_length_join (start := 105691)
    (left := 4000) (right := 4000) (middle := 109691)
    (length := 8000) (a := 98) (b := 107) rfl rfl count_105691_109691 count_109691_113691

private theorem count_113691_115691 : (extraElevenIndexRange 113691 2000).length = 45 :=
  extra_eleven_index_range_length_join (start := 113691)
    (left := 1000) (right := 1000) (middle := 114691)
    (length := 2000) (a := 24) (b := 21) rfl rfl count_113691_114691 count_114691_115691

private theorem count_115691_117691 : (extraElevenIndexRange 115691 2000).length = 59 :=
  extra_eleven_index_range_length_join (start := 115691)
    (left := 1000) (right := 1000) (middle := 116691)
    (length := 2000) (a := 33) (b := 26) rfl rfl count_115691_116691 count_116691_117691

private theorem count_113691_117691 : (extraElevenIndexRange 113691 4000).length = 104 :=
  extra_eleven_index_range_length_join (start := 113691)
    (left := 2000) (right := 2000) (middle := 115691)
    (length := 4000) (a := 45) (b := 59) rfl rfl count_113691_115691 count_115691_117691

private theorem count_117691_119691 : (extraElevenIndexRange 117691 2000).length = 52 :=
  extra_eleven_index_range_length_join (start := 117691)
    (left := 1000) (right := 1000) (middle := 118691)
    (length := 2000) (a := 30) (b := 22) rfl rfl count_117691_118691 count_118691_119691

private theorem count_119691_121238 : (extraElevenIndexRange 119691 1547).length = 47 :=
  extra_eleven_index_range_length_join (start := 119691)
    (left := 1000) (right := 547) (middle := 120691)
    (length := 1547) (a := 24) (b := 23) rfl rfl count_119691_120691 count_120691_121238

private theorem count_117691_121238 : (extraElevenIndexRange 117691 3547).length = 99 :=
  extra_eleven_index_range_length_join (start := 117691)
    (left := 2000) (right := 1547) (middle := 119691)
    (length := 3547) (a := 52) (b := 47) rfl rfl count_117691_119691 count_119691_121238

private theorem count_113691_121238 : (extraElevenIndexRange 113691 7547).length = 203 :=
  extra_eleven_index_range_length_join (start := 113691)
    (left := 4000) (right := 3547) (middle := 117691)
    (length := 7547) (a := 104) (b := 99) rfl rfl count_113691_117691 count_117691_121238

theorem extra_eleven_middle_length_part3 : (extraElevenIndexRange 105691 15547).length = 408 :=
  extra_eleven_index_range_length_join (start := 105691)
    (left := 8000) (right := 7547) (middle := 113691)
    (length := 15547) (a := 205) (b := 203) rfl rfl count_105691_113691 count_113691_121238

#print axioms extra_eleven_middle_length_part3

end OMA.Erdos1052Z11NineSingleElevenExtraPrimeRange
