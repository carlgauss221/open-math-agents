import Erdos1052Z11NearEightLargeFirstNearCheck079Part00
import Erdos1052Z11NearEightLargeFirstNearCheck079Part01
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

theorem nearEightLargeFirstNearBlock127Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 842465452428012702013 ([177917354031751407391,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 842465452428012702013 ([177917354031751407391,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock127Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 842465452428012702013 ([177917354031751407391,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 842465452428012702013 ([177917354031751407391,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock127Head0SplitS7SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 842465452428012702013 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 842465452428012702013 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock127Head0SplitS7SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 842465452428012702013 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 2).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 842465452428012702013 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock127Head0SplitS7SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 842465452428012702013 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 4).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 842465452428012702013 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock127Head0SplitS7SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 842465452428012702013 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 842465452428012702013 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock127Head0SplitS7Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 842465452428012702013 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock127Head0SplitS7SplitT0
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock127Head0SplitS7SplitT1
    (all_of_parent_slice (i := 4) (k := 9) nearEightLargeFirstNearBlock127Head0SplitS7SplitT2
    (nearEightLargeFirstNearBlock127Head0SplitS7SplitTail)))

theorem nearEightLargeFirstNearBlock127Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 842465452428012702013 ([177917354031751407391,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 10).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 842465452428012702013 ([177917354031751407391,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 842465452428012702013 ([177917354031751407391,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 10).take 1 = [1149339649797187947661])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock127Head0SplitS7Split)

theorem nearEightLargeFirstNearBlock127Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 842465452428012702013 ([177917354031751407391,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 842465452428012702013 ([177917354031751407391,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock127Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 574669824898593973831, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock127Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock127Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock127Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock127Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock127Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstNearBlock127Head0SplitS5
    (all_of_parent_slice (i := 8) (k := 2) nearEightLargeFirstNearBlock127Head0SplitS6
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstNearBlock127Head0SplitS7
    (nearEightLargeFirstNearBlock127Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock127Head0 :
    ((squareFirstNearHeads127.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads127.drop 0).take 1 = [(177917354031751407391, 574669824898593973831, 842465452428012702013)])
    nearEightLargeFirstNearBlock127Head0Split

theorem nearEightLargeFirstNearBlock127Tail :
    (squareFirstNearHeads127.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock127 :
    squareFirstNearHeads127.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock127Head0
    (nearEightLargeFirstNearBlock127Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
