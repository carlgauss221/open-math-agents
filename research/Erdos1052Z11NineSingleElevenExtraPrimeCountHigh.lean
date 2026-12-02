import Erdos1052Z11NineSingleElevenExtraPrimeCountHighPart0
import Erdos1052Z11NineSingleElevenExtraPrimeCountHighPart1
import Erdos1052Z11NineSingleElevenExtraPrimeCountHighPart2
import Erdos1052Z11NineSingleElevenExtraPrimeCountHighPart3

namespace OMA.Erdos1052Z11NineSingleElevenExtraPrimeRange

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

private theorem count_60691_90691 : (extraElevenIndexRange 60691 30000).length = 824 :=
  extra_eleven_index_range_length_join (start := 60691)
    (left := 15000) (right := 15000) (middle := 75691)
    (length := 30000) (a := 429) (b := 395) rfl rfl extra_eleven_middle_length_part0 extra_eleven_middle_length_part1

private theorem count_90691_121238 : (extraElevenIndexRange 90691 30547).length = 814 :=
  extra_eleven_index_range_length_join (start := 90691)
    (left := 15000) (right := 15547) (middle := 105691)
    (length := 30547) (a := 406) (b := 408) rfl rfl extra_eleven_middle_length_part2 extra_eleven_middle_length_part3

theorem extra_eleven_middle_length : (extraElevenIndexRange 60691 60547).length = 1638 :=
  extra_eleven_index_range_length_join (start := 60691)
    (left := 30000) (right := 30547) (middle := 90691)
    (length := 60547) (a := 824) (b := 814) rfl rfl count_60691_90691 count_90691_121238

private theorem count_121238_122238 : (extraElevenIndexRange 121238 1000).length = 39 := by
  decide +kernel

private theorem count_122238_123238 : (extraElevenIndexRange 122238 1000).length = 21 := by
  decide +kernel

private theorem count_123238_124238 : (extraElevenIndexRange 123238 1000).length = 26 := by
  decide +kernel

private theorem count_124238_124934 : (extraElevenIndexRange 124238 696).length = 14 := by
  decide +kernel

private theorem count_121238_123238 : (extraElevenIndexRange 121238 2000).length = 60 :=
  extra_eleven_index_range_length_join (start := 121238)
    (left := 1000) (right := 1000) (middle := 122238)
    (length := 2000) (a := 39) (b := 21) rfl rfl count_121238_122238 count_122238_123238

private theorem count_123238_124934 : (extraElevenIndexRange 123238 1696).length = 40 :=
  extra_eleven_index_range_length_join (start := 123238)
    (left := 1000) (right := 696) (middle := 124238)
    (length := 1696) (a := 26) (b := 14) rfl rfl count_123238_124238 count_124238_124934

theorem extra_eleven_high_length : (extraElevenIndexRange 121238 3696).length = 100 :=
  extra_eleven_index_range_length_join (start := 121238)
    (left := 2000) (right := 1696) (middle := 123238)
    (length := 3696) (a := 60) (b := 40) rfl rfl count_121238_123238 count_123238_124934

#print axioms extra_eleven_middle_length
#print axioms extra_eleven_high_length

end OMA.Erdos1052Z11NineSingleElevenExtraPrimeRange
