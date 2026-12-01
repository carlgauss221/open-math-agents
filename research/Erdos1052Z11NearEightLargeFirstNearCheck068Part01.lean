import Erdos1052Z11NearEightLargeFirstNearCheck068Part00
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

theorem nearEightLargeFirstNearBlock110Tail :
    (squareFirstNearHeads110.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock110 :
    squareFirstNearHeads110.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock110Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock110Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock110Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock110Head3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock110Head4
    (nearEightLargeFirstNearBlock110Tail)))))

theorem nearEightLargeFirstNearBlock111Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 18505519322966204489971 (extendProducts ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 18505519322966204489971 (extendProducts ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock111Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 18505519322966204489971 (extendProducts ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 3).take 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 18505519322966204489971 (extendProducts ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock111Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 18505519322966204489971 (extendProducts ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 18505519322966204489971 (extendProducts ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock111Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 18505519322966204489971 (extendProducts ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock111Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 10) nearEightLargeFirstNearBlock111Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock111Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock111Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [18505519322966204489971])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock111Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock111Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 19606468684492554823507 (extendProducts ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 19606468684492554823507 (extendProducts ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock111Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 19606468684492554823507 (extendProducts ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 19606468684492554823507 (extendProducts ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock111Head0SplitS1SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 19606468684492554823507 (extendProducts ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)).drop 9).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 19606468684492554823507 (extendProducts ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock111Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 19606468684492554823507 (extendProducts ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)).drop 14).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 19606468684492554823507 (extendProducts ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock111Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 19606468684492554823507 (extendProducts ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock111Head0SplitS1SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock111Head0SplitS1SplitT1
    (all_of_parent_slice (i := 9) (k := 5) nearEightLargeFirstNearBlock111Head0SplitS1SplitT2
    (nearEightLargeFirstNearBlock111Head0SplitS1SplitTail)))

theorem nearEightLargeFirstNearBlock111Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 574669824898593973831 ([177917354031751407391,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [19606468684492554823507])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock111Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
