import Erdos1052Z11NineSingleElevenExtraOverlapCountSupport

namespace OMA.Erdos1052Z11NineSingleElevenExtraOverlapCountPart01

open OMA.Erdos1052Z11NearElevenSmallDivisorData
open OMA.Erdos1052Z11NineSingleElevenExtraOverlapCountSupport (extraOverlapCount singleOverlapTest)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem count02 :
    extraOverlapCount singleOverlapTest divisorRowsPart02 = 177 := by
  decide +kernel

#print axioms count02

theorem count03 :
    extraOverlapCount singleOverlapTest divisorRowsPart03 = 186 := by
  decide +kernel

#print axioms count03

end OMA.Erdos1052Z11NineSingleElevenExtraOverlapCountPart01
