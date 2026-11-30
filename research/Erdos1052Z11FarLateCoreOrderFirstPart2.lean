import Erdos1052Z11FarLateCoreOrderArithmetic

namespace OMA.Erdos1052Z11FarLateCoreOrderArithmetic

open OMA.Erdos1052Z11FarLateMultiplierData (farLateCoreMultiplierList)

set_option maxRecDepth 18000
set_option maxHeartbeats 0

set_option exponentiation.threshold 6000

theorem first_chunk_4_check :
    coreEighthListCheck (((farLateCoreMultiplierList 57541523965341613).drop 5).take 2) = true := by
  decide +kernel

theorem first_chunk_5_check :
    coreEighthListCheck (((farLateCoreMultiplierList 57541523965341613).drop 7).take 2) = true := by
  decide +kernel

theorem first_chunk_6_check :
    coreEighthListCheck (((farLateCoreMultiplierList 57541523965341613).drop 9).take 3) = true := by
  decide +kernel


end OMA.Erdos1052Z11FarLateCoreOrderArithmetic
