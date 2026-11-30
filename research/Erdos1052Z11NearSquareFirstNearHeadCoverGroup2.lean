import Erdos1052Z11NearSquareFirstNearHeadCoverData

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal
  (squareHeads squareFirstChoices squareSecondChoices squareThirdChoices)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512


theorem squareFirstNearHeadBranch1 :
    squareFirstNearHeadBranch 117845041088275939327 = squareFirstNearHeadGroup1 := by
  decide +kernel

end OMA.Erdos1052Z11NearSquareNumerics
