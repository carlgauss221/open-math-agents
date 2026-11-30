import Erdos1052Z11NearSquareFirstNearHeadCoverData

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal
  (squareHeads squareFirstChoices squareSecondChoices squareThirdChoices)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512


theorem squareFirstNearHeadBranch8 :
    squareFirstNearHeadBranch 487300670404803166207 = squareFirstNearHeadGroup8 := by
  decide +kernel


theorem squareFirstNearHeadBranch9 :
    squareFirstNearHeadBranch 498650091216252698623 = squareFirstNearHeadGroup9 := by
  decide +kernel


theorem squareFirstNearHeadBranch10 :
    squareFirstNearHeadBranch 527497616439822516223 = squareFirstNearHeadGroup10 := by
  decide +kernel


theorem squareFirstNearHeadBranch11 :
    squareFirstNearHeadBranch 574669824898593973831 = squareFirstNearHeadGroup11 := by
  decide +kernel


theorem squareFirstNearHeadBranch12 :
    squareFirstNearHeadBranch 648147725985517666303 = squareFirstNearHeadGroup12 := by
  decide +kernel


theorem squareFirstNearHeadBranch13 :
    squareFirstNearHeadBranch 842465452428012702013 = squareFirstNearHeadGroup13 := by
  decide +kernel


theorem squareFirstNearHeadBranch14 :
    squareFirstNearHeadBranch 921302829984080986111 = squareFirstNearHeadGroup14 := by
  decide +kernel


theorem squareFirstNearHeadBranch15 :
    squareFirstNearHeadBranch 935394667426513682431 = squareFirstNearHeadGroup15 := by
  decide +kernel


theorem squareFirstNearHeadBranch16 :
    squareFirstNearHeadBranch 942757631008264484863 = squareFirstNearHeadGroup16 := by
  decide +kernel

end OMA.Erdos1052Z11NearSquareNumerics
