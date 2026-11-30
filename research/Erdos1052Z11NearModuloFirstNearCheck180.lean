import Erdos1052Z11NearModuloTraversal
import Erdos1052Z11NearSquareFirstNearHeads

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareHeads squareFourthChoices squareFifthChoices)
open OMA.Erdos1052Z11NearModuloTraversal
  (thresholdProfileCheck thresholdHeadCheck thresholdHeadFourthCheck thresholdAtFifth thresholdAtFourth)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem squareFirstNearHeads154Row0Fourth3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 498650091216252698623 (nearPrefixProducts 57541523965341613 25364273089539473407 [222800780807521697791,342821937246779184127,498650091216252698623])).drop 3).take 1).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (222800780807521697791,342821937246779184127,498650091216252698623)) = true := by
  decide +kernel

theorem squareFirstNearHeads154Row0Fourth4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 498650091216252698623 (nearPrefixProducts 57541523965341613 25364273089539473407 [222800780807521697791,342821937246779184127,498650091216252698623])).drop 4).take 3).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (222800780807521697791,342821937246779184127,498650091216252698623)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
