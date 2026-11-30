import Erdos1052Z11NearSquareSecondFartherCheck012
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

theorem squareSecondFartherHeads10Row8Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,342821937246779184127,1545350439897193424527) = true := by
  decide +kernel

theorem squareSecondFartherHeads10Row9Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,342821937246779184127,1684930904856882839551) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
