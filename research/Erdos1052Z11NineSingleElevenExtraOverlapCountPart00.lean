import Erdos1052Z11NineSingleElevenExtraOverlapCountSupport

namespace OMA.Erdos1052Z11NineSingleElevenExtraOverlapCountPart00

open OMA.Erdos1052Z11NearElevenSmallDivisorData
open OMA.Erdos1052Z11NineSingleElevenExtraOverlapCountSupport (extraOverlapCount singleOverlapTest)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem count00 :
    extraOverlapCount singleOverlapTest divisorRowsPart00 = 173 := by
  decide +kernel

#print axioms count00

theorem count01 :
    extraOverlapCount singleOverlapTest divisorRowsPart01 = 170 := by
  decide +kernel

#print axioms count01

end OMA.Erdos1052Z11NineSingleElevenExtraOverlapCountPart00
