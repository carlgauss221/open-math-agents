import Erdos1052Z11NineSingleElevenExtraOverlapCountSupport
import Erdos1052Z11FarSingleElevenHighCounts

namespace OMA.Erdos1052Z11NineSingleElevenExtraOverlapCountPart04

open OMA.Erdos1052Z11NearElevenSmallDivisorData
open OMA.Erdos1052Z11NineSingleElevenExtraOverlapCountSupport (extraOverlapCount singleOverlapTest)
open OMA.Erdos1052Z11FarSingleElevenHighCounts (highOverlapTest)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem count08 :
    extraOverlapCount singleOverlapTest divisorRowsPart08 = 170 := by
  decide +kernel

#print axioms count08

theorem count09 :
    extraOverlapCount singleOverlapTest divisorRowsPart09 = 22 := by
  decide +kernel

#print axioms count09

theorem high_count08 :
    extraOverlapCount highOverlapTest divisorRowsPart08 = 8 := by
  decide +kernel

#print axioms high_count08

theorem high_count09 :
    extraOverlapCount highOverlapTest divisorRowsPart09 = 22 := by
  decide +kernel

#print axioms high_count09

end OMA.Erdos1052Z11NineSingleElevenExtraOverlapCountPart04
