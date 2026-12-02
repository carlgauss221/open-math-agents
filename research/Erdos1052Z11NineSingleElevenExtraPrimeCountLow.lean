import Erdos1052Z11NineSingleElevenExtraPrimeCountLowPart0
import Erdos1052Z11NineSingleElevenExtraPrimeCountLowPart1
import Erdos1052Z11NineSingleElevenExtraPrimeCountLowPart2

namespace OMA.Erdos1052Z11NineSingleElevenExtraPrimeRange

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

private theorem extra_eleven_low_lengthRight : (extraElevenIndexRange 20191 40500).length = 1216 :=
  extra_eleven_index_range_length_join
    (start := 20191) (left := 20000) (right := 20500) (middle := 40191) (length := 40500)
    (a := 605) (b := 611) rfl rfl extra_eleven_low_part_1 extra_eleven_low_part_2

theorem extra_eleven_low_length : (extraElevenIndexRange 191 60500).length = 1942 :=
  extra_eleven_index_range_length_join
    (start := 191) (left := 20000) (right := 40500) (middle := 20191) (length := 60500)
    (a := 726) (b := 1216) rfl rfl extra_eleven_low_part_0 extra_eleven_low_lengthRight

#print axioms extra_eleven_low_length

end OMA.Erdos1052Z11NineSingleElevenExtraPrimeRange
