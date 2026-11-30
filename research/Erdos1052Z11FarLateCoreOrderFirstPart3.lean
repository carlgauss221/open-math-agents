import Erdos1052Z11FarLateCoreOrderArithmetic

namespace OMA.Erdos1052Z11FarLateCoreOrderArithmetic

open OMA.Erdos1052Z11FarLateMultiplierData (farLateCoreMultiplierList)

set_option maxRecDepth 18000
set_option maxHeartbeats 0

set_option exponentiation.threshold 6000

theorem first_chunk_7_check :
    coreEighthListCheck (((farLateCoreMultiplierList 57541523965341613).drop 12).take 5) = true := by
  decide +kernel

theorem first_chunk_8_check :
    coreEighthListCheck (((farLateCoreMultiplierList 57541523965341613).drop 17).take 6) = true := by
  decide +kernel

theorem first_chunk_9_check :
    coreEighthListCheck (((farLateCoreMultiplierList 57541523965341613).drop 23).take 8) = true := by
  decide +kernel


end OMA.Erdos1052Z11FarLateCoreOrderArithmetic
