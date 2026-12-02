import Erdos1052Z11NineSingleElevenExtraOverlapCountSupport

namespace OMA.Erdos1052Z11NineSingleElevenExtraOverlapCountPart02

open OMA.Erdos1052Z11NearElevenSmallDivisorData
open OMA.Erdos1052Z11NineSingleElevenExtraOverlapCountSupport (extraOverlapCount singleOverlapTest)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem count04 :
    extraOverlapCount singleOverlapTest divisorRowsPart04 = 160 := by
  decide +kernel

#print axioms count04

theorem count05 :
    extraOverlapCount singleOverlapTest divisorRowsPart05 = 168 := by
  decide +kernel

#print axioms count05

end OMA.Erdos1052Z11NineSingleElevenExtraOverlapCountPart02
