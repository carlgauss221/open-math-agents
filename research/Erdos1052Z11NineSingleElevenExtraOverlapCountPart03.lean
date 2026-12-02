import Erdos1052Z11NineSingleElevenExtraOverlapCountSupport

namespace OMA.Erdos1052Z11NineSingleElevenExtraOverlapCountPart03

open OMA.Erdos1052Z11NearElevenSmallDivisorData
open OMA.Erdos1052Z11NineSingleElevenExtraOverlapCountSupport (extraOverlapCount singleOverlapTest)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem count06 :
    extraOverlapCount singleOverlapTest divisorRowsPart06 = 174 := by
  decide +kernel

#print axioms count06

theorem count07 :
    extraOverlapCount singleOverlapTest divisorRowsPart07 = 177 := by
  decide +kernel

#print axioms count07

end OMA.Erdos1052Z11NineSingleElevenExtraOverlapCountPart03
