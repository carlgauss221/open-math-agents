import Erdos1052Z11NearEightLargeFirstNearCheck124Part00
import Erdos1052Z11NearEightLargeFirstNearCheck124Part01
import Erdos1052Z11NearEightLargeFirstNearCheck124Part02
import Erdos1052Z11NearEightLargeFirstNearCheck124Part03
import Erdos1052Z11NearEightLargeFirstNearCheck123
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstNearHeads

namespace OMA.Erdos1052Z11NearEightLargePrefixTraversal

open OMA.Erdos1052Z11NearSquareNumerics
open OMA.Erdos1052Z11NearSquareEarlyTraversal
  (squareFourthChoices squareFifthChoices squareSixthChoices)
open OMA.Erdos1052Z11NearFifthDenominatorTraversal
open OMA.Erdos1052Z11NearEightLargeWindows (nearEightLargeMayFillGap)
open OMA.Erdos1052Z11NearEightLargeLateTraversal (nearEightLargeAtSixth)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)
open OMA.Erdos1052Z11NearExactTwelveEighthCritical (verified_singleton_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem nearEightLargeFirstNearBlock194Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 1197513616878056488663 ([222800780807521697791,498650091216252698623,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 1197513616878056488663 ([222800780807521697791,498650091216252698623,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock194Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 1197513616878056488663 ([222800780807521697791,498650091216252698623,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 1197513616878056488663 ([222800780807521697791,498650091216252698623,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock194Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 1197513616878056488663 ([222800780807521697791,498650091216252698623,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 1197513616878056488663 ([222800780807521697791,498650091216252698623,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock194Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 498650091216252698623, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock194Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 3) nearEightLargeFirstNearBlock194Head1SplitS1
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeFirstNearBlock194Head1SplitS2
    (nearEightLargeFirstNearBlock194Head1SplitTail)))

theorem nearEightLargeFirstNearBlock194Head1 :
    ((squareFirstNearHeads194.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads194.drop 1).take 1 = [(222800780807521697791, 498650091216252698623, 1197513616878056488663)])
    nearEightLargeFirstNearBlock194Head1Split

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
