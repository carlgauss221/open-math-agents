import Erdos1052Z11NearSquareSecondFartherCheck080
import Erdos1052Z11NearSquareSecondFartherHeads

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareHeads squareFourthChoices squareFifthChoices)
open OMA.Erdos1052Z11NearSquareTraversal
  (squareProfileCheck squareHeadCheck squareHeadFourthCheck squareAtFifth squareAtFourth)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem squareSecondFartherHeads66Row21Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (117845041088275939327,487300670404803166207,527497616439822516223) = true := by
  decide +kernel

theorem squareSecondFartherHeads66Row22Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (117845041088275939327,487300670404803166207,574669824898593973831) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
