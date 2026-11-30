import Erdos1052Z11NearSquareFirstNearHeadCoverData

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal
  (squareHeads squareFirstChoices squareSecondChoices squareThirdChoices)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512


theorem squareFirstNearHeadBranch3 :
    squareFirstNearHeadBranch 222800780807521697791 = squareFirstNearHeadGroup3 := by
  decide +kernel

end OMA.Erdos1052Z11NearSquareNumerics
