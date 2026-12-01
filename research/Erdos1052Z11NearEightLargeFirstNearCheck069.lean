import Erdos1052Z11NearEightLargeFirstNearCheck069Part00
import Erdos1052Z11NearEightLargeFirstNearCheck069Part01
import Erdos1052Z11NearEightLargeFirstNearCheck069Part02
import Erdos1052Z11NearEightLargeFirstNearCheck069Part03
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

theorem nearEightLargeFirstNearBlock113Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 921302829984080986111 1545350439897193424527 (extendProducts ([177917354031751407391,498650091216252698623,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)).drop 2).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 921302829984080986111 1545350439897193424527 (extendProducts ([177917354031751407391,498650091216252698623,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock113Head0SplitS1SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 921302829984080986111 1545350439897193424527 (extendProducts ([177917354031751407391,498650091216252698623,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 921302829984080986111 1545350439897193424527 (extendProducts ([177917354031751407391,498650091216252698623,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock113Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 921302829984080986111 1545350439897193424527 (extendProducts ([177917354031751407391,498650091216252698623,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 921302829984080986111 1545350439897193424527 (extendProducts ([177917354031751407391,498650091216252698623,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock113Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 921302829984080986111 1545350439897193424527 (extendProducts ([177917354031751407391,498650091216252698623,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock113Head0SplitS1SplitT0
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock113Head0SplitS1SplitT1
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstNearBlock113Head0SplitS1SplitT2
    (nearEightLargeFirstNearBlock113Head0SplitS1SplitTail)))

theorem nearEightLargeFirstNearBlock113Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 921302829984080986111 ([177917354031751407391,498650091216252698623,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 921302829984080986111 ([177917354031751407391,498650091216252698623,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 921302829984080986111 ([177917354031751407391,498650091216252698623,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [1545350439897193424527])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock113Head0SplitS1Split)

theorem nearEightLargeFirstNearBlock113Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 921302829984080986111 1684930904856882839551 (extendProducts ([177917354031751407391,498650091216252698623,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 921302829984080986111 1684930904856882839551 (extendProducts ([177917354031751407391,498650091216252698623,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
