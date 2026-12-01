import Erdos1052Z11NearEightLargeFirstNearCheck079Part00
import Erdos1052Z11NearEightLargeFirstNearCheck079Part01
import Erdos1052Z11NearEightLargeFirstNearCheck079Part02
import Erdos1052Z11NearEightLargeFirstNearCheck079Part03
import Erdos1052Z11NearEightLargeFirstNearCheck078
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

theorem nearEightLargeFirstNearBlock128Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 2).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock128Head0SplitS4SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 5).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock128Head0SplitS4SplitT3 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 12).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock128Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock128Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock128Head0SplitS4SplitT0
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeFirstNearBlock128Head0SplitS4SplitT1
    (all_of_parent_slice (i := 5) (k := 7) nearEightLargeFirstNearBlock128Head0SplitS4SplitT2
    (all_of_parent_slice (i := 12) (k := 1) nearEightLargeFirstNearBlock128Head0SplitS4SplitT3
    (nearEightLargeFirstNearBlock128Head0SplitS4SplitTail))))

theorem nearEightLargeFirstNearBlock128Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 1 = [1149339649797187947661])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock128Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock128Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock128Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 574669824898593973831, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock128Head0SplitS0
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock128Head0SplitS1
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstNearBlock128Head0SplitS2
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeFirstNearBlock128Head0SplitS3
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstNearBlock128Head0SplitS4
    (nearEightLargeFirstNearBlock128Head0SplitTail)))))

theorem nearEightLargeFirstNearBlock128Head0 :
    ((squareFirstNearHeads128.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads128.drop 0).take 1 = [(177917354031751407391, 574669824898593973831, 921302829984080986111)])
    nearEightLargeFirstNearBlock128Head0Split

theorem nearEightLargeFirstNearBlock128Tail :
    (squareFirstNearHeads128.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock128 :
    squareFirstNearHeads128.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock128Head0
    (nearEightLargeFirstNearBlock128Tail)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
