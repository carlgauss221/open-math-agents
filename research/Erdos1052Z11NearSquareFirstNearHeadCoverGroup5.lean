import Erdos1052Z11NearSquareFirstNearHeadCoverData

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal
  (squareHeads squareFirstChoices squareSecondChoices squareThirdChoices)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512


theorem squareFirstNearHeadBranch0 :
    squareFirstNearHeadBranch 111400390403704158943 = squareFirstNearHeadGroup0 := by
  decide +kernel


theorem squareFirstNearHeadBranch7 :
    squareFirstNearHeadBranch 421232720687428272127 = squareFirstNearHeadGroup7 := by
  decide +kernel

end OMA.Erdos1052Z11NearSquareNumerics
