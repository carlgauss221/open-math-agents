import Erdos1052Z11FarShortElevenPrimeNestedKernel

namespace OMA.Erdos1052Z11FarShortElevenPrimeNested

open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)

set_option maxRecDepth 28000
set_option maxHeartbeats 22000000

theorem nested_core_slice_0_0123 :
    nestedCoreCheck 57541523965341613
      (((farSmallBinaryCoreMultiplierList 57541523965341613).drop 123).take 361) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarShortElevenPrimeNested
