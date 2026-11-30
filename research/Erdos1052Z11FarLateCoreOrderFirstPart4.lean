import Erdos1052Z11FarLateCoreOrderArithmetic

namespace OMA.Erdos1052Z11FarLateCoreOrderArithmetic

open OMA.Erdos1052Z11FarLateMultiplierData (farLateCoreMultiplierList)

set_option maxRecDepth 18000
set_option maxHeartbeats 0

set_option exponentiation.threshold 6000

theorem first_chunk_10_check :
    coreEighthListCheck (((farLateCoreMultiplierList 57541523965341613).drop 31).take 13) = true := by
  decide +kernel

theorem first_chunk_11_check :
    coreEighthListCheck (((farLateCoreMultiplierList 57541523965341613).drop 44).take 47) = true := by
  decide +kernel

theorem first_chunk_12_check :
    coreEighthListCheck ((farLateCoreMultiplierList 57541523965341613).drop 91) = true := by
  decide +kernel


end OMA.Erdos1052Z11FarLateCoreOrderArithmetic
