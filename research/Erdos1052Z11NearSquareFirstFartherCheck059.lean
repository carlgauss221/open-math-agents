import Erdos1052Z11NearSquareFirstFartherHeads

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

theorem squareFirstFartherHeads48Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 498650091216252698623 (nearPrefixProducts 57541523965341613 40509232342592651263 [70243201813508792023,177917354031751407391,498650091216252698623])).drop 0).take 2).all (squareHeadFourthCheck 57541523965341613 40509232342592651263 (70243201813508792023,177917354031751407391,498650091216252698623)) = true := by
  decide +kernel

theorem squareFirstFartherHeads48Row0Fourth1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 177917354031751407391 498650091216252698623 (nearPrefixProducts 57541523965341613 40509232342592651263 [70243201813508792023,177917354031751407391,498650091216252698623])).drop 2).take 1).all (squareHeadFourthCheck 57541523965341613 40509232342592651263 (70243201813508792023,177917354031751407391,498650091216252698623)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
