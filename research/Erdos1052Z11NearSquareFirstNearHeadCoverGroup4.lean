import Erdos1052Z11NearSquareFirstNearHeadCoverData

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal
  (squareHeads squareFirstChoices squareSecondChoices squareThirdChoices)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512


theorem squareFirstNearHeadBranch5 :
    squareFirstNearHeadBranch 342821937246779184127 = squareFirstNearHeadGroup5 := by
  decide +kernel


theorem squareFirstNearHeadBranch6 :
    squareFirstNearHeadBranch 383634630657928331263 = squareFirstNearHeadGroup6 := by
  decide +kernel

end OMA.Erdos1052Z11NearSquareNumerics
