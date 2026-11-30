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

theorem squareSecondFartherHeads20Row0Fourth1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 (nearPrefixProducts 57541523968855453 40509232342592651263 [70243201813508792023,117845041088275939327,1371287748987116736511])).drop 1).take 1).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (70243201813508792023,117845041088275939327,1371287748987116736511)) = true := by
  decide +kernel

theorem squareSecondFartherHeads20Row0Fourth2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 (nearPrefixProducts 57541523968855453 40509232342592651263 [70243201813508792023,117845041088275939327,1371287748987116736511])).drop 2).take 1).all (squareHeadFourthCheck 57541523968855453 40509232342592651263 (70243201813508792023,117845041088275939327,1371287748987116736511)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
