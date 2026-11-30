import Erdos1052Z11NearSquareSecondFartherCheck042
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

theorem squareSecondFartherHeads34Row18Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (70243201813508792023,527497616439822516223,935394667426513682431) = true := by
  decide +kernel

theorem squareSecondFartherHeads34Row19Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (70243201813508792023,527497616439822516223,942757631008264484863) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
