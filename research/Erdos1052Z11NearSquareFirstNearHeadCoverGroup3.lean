import Erdos1052Z11NearSquareFirstNearHeadCoverData

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal
  (squareHeads squareFirstChoices squareSecondChoices squareThirdChoices)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512


theorem squareFirstNearHeadBranch4 :
    squareFirstNearHeadBranch 314422407899058274303 = squareFirstNearHeadGroup4 := by
  decide +kernel

end OMA.Erdos1052Z11NearSquareNumerics
