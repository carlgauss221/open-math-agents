import Erdos1052Z11NearEightLargeFirstNearCheck068Part00
import Erdos1052Z11NearEightLargeFirstNearCheck068Part01
import Erdos1052Z11NearEightLargeFirstNearCheck068Part02
import Erdos1052Z11NearEightLargeFirstNearCheck067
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

theorem nearEightLargeFirstNearBlock111Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 39212932150208625594367 (extendProducts ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 39212932150208625594367 (extendProducts ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock111Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 39212932150208625594367 (extendProducts ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 39212932150208625594367 (extendProducts ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock111Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 39212932150208625594367 (extendProducts ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 39212932150208625594367 (extendProducts ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock111Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 39212932150208625594367 (extendProducts ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock111Head0SplitS4SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstNearBlock111Head0SplitS4SplitT1
    (nearEightLargeFirstNearBlock111Head0SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock111Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [39212932150208625594367])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock111Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock111Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock111Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock111Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock111Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock111Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 498650091216252698623, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock111Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock111Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock111Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock111Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock111Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock111Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock111Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 6) nearEightLargeFirstNearBlock111Head0SplitS7
    (nearEightLargeFirstNearBlock111Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock111Head0 :
    ((squareFirstNearHeads111.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads111.drop 0).take 1 = [(177917354031751407391, 498650091216252698623, 574669824898593973831)])
    nearEightLargeFirstNearBlock111Head0Split

theorem nearEightLargeFirstNearBlock111Tail :
    (squareFirstNearHeads111.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock111 :
    squareFirstNearHeads111.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock111Head0
    (nearEightLargeFirstNearBlock111Tail)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
