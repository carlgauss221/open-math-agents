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

theorem nearEightLargeFirstNearBlock126Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1994594657339799240703])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock126Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock126Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock126Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 2450808588881491496767 (extendProducts ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 2450808588881491496767 (extendProducts ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock126Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 2450808588881491496767 (extendProducts ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 2450808588881491496767 (extendProducts ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock126Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 2450808588881491496767 (extendProducts ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 2450808588881491496767 (extendProducts ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock126Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 2450808588881491496767 (extendProducts ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock126Head0SplitS2SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstNearBlock126Head0SplitS2SplitT1
    (nearEightLargeFirstNearBlock126Head0SplitS2SplitTail))

theorem nearEightLargeFirstNearBlock126Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1 = [2450808588881491496767])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock126Head0SplitS2Split)

theorem nearEightLargeFirstNearBlock126Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock126Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock126Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 574669824898593973831, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock126Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock126Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock126Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock126Head0SplitS3
    (nearEightLargeFirstNearBlock126Head0SplitTail))))

theorem nearEightLargeFirstNearBlock126Head0 :
    ((squareFirstNearHeads126.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads126.drop 0).take 1 = [(177917354031751407391, 574669824898593973831, 648147725985517666303)])
    nearEightLargeFirstNearBlock126Head0Split

theorem nearEightLargeFirstNearBlock126Tail :
    (squareFirstNearHeads126.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock126 :
    squareFirstNearHeads126.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock126Head0
    (nearEightLargeFirstNearBlock126Tail)

theorem nearEightLargeFirstNearBlock127Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 842465452428012702013 ([177917354031751407391,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 574669824898593973831 842465452428012702013 ([177917354031751407391,574669824898593973831,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
