import Erdos1052Z11NearSquareSecondFartherCheck074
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

theorem squareSecondFartherHeads62Row10Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (104485412229994807747,383634630657928331263,487300670404803166207) = true := by
  decide +kernel

theorem squareSecondFartherHeads62Row11Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (104485412229994807747,383634630657928331263,527497616439822516223) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
