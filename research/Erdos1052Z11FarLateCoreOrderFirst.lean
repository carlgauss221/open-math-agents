import Erdos1052Z11FarLateCoreOrderFirstPart1
import Erdos1052Z11FarLateCoreOrderFirstPart2
import Erdos1052Z11FarLateCoreOrderFirstPart3
import Erdos1052Z11FarLateCoreOrderFirstPart4

namespace OMA.Erdos1052Z11FarLateCoreOrderArithmetic

open OMA.Erdos1052Z11FarLateMultiplierData (farLateCoreMultiplierList)

set_option maxRecDepth 18000
set_option maxHeartbeats 0

theorem first_pure_core_check :
    pureCoreListCheck (farLateCoreMultiplierList 57541523965341613) = true := by
  decide +kernel

private def chunks : List (List ℕ) :=
    [ (farLateCoreMultiplierList 57541523965341613).take 1,
      ((farLateCoreMultiplierList 57541523965341613).drop 1).take 2,
      ((farLateCoreMultiplierList 57541523965341613).drop 3).take 2,
      ((farLateCoreMultiplierList 57541523965341613).drop 5).take 2,
      ((farLateCoreMultiplierList 57541523965341613).drop 7).take 2,
      ((farLateCoreMultiplierList 57541523965341613).drop 9).take 3,
      ((farLateCoreMultiplierList 57541523965341613).drop 12).take 5,
      ((farLateCoreMultiplierList 57541523965341613).drop 17).take 6,
      ((farLateCoreMultiplierList 57541523965341613).drop 23).take 8,
      ((farLateCoreMultiplierList 57541523965341613).drop 31).take 13,
      ((farLateCoreMultiplierList 57541523965341613).drop 44).take 47,
      (farLateCoreMultiplierList 57541523965341613).drop 91 ]

theorem first_core_eighth_check :
    coreEighthListCheck (farLateCoreMultiplierList 57541523965341613) = true := by
  apply core_eighth_list_check_of_chunks (chunks := chunks)
  · decide +kernel
  · simp only [chunks, List.all_cons,
      first_chunk_1_check, first_chunk_2_check, first_chunk_3_check, first_chunk_4_check,
      first_chunk_5_check, first_chunk_6_check, first_chunk_7_check, first_chunk_8_check,
      first_chunk_9_check, first_chunk_10_check, first_chunk_11_check, first_chunk_12_check,
      List.all_nil, Bool.and_self]

end OMA.Erdos1052Z11FarLateCoreOrderArithmetic
